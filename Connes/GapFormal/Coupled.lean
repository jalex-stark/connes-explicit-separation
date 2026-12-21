import Connes.GapFormal.Exterior
import Connes.GapFormal.Feasible

/-! Dinur/paper/costmoving.tex. The two conditional laws are used only
through their marginals and a maximal correlation bound (sec:moving). -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset

section
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1200000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]

/-- Scalar variance under a finite draw. -/
def variance (p : Draw X) (f : X → ℝ) := p.E (fun x => (f x)^2) - (p.E f)^2

/-- Mean squared vector norm minus the squared norm of its mean. -/
def var (p : Draw X) (f : X → ι → ℂ) := p.E (fun x => N₂ (f x)) - N₂ (p.mean f)

/-- Scalar covariance after centering. Use variable positive weights in Young's inequality, in
particular weights one and three halves. -/
structure Coupled (p : Draw X) (q : Draw Y) (μ : Draw (X × Y)) (s : ℝ) : Prop where
  left : ∀ f, μ.E (fun z => f z.1) = p.E f
  right : ∀ f, μ.E (fun z => f z.2) = q.E f
  cov : ∀ (f : X → ℝ) (g : Y → ℝ) (a : ℝ), 0 < a →
    2*|μ.E (fun z => f z.1*g z.2) - p.E f*q.E g| ≤
      s*(a*variance p f+a⁻¹*variance q g)

variable {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s : ℝ}

/-- Vector variance is nonnegative by convexity. -/
lemma var_nn (p : Draw X) (f : X → ι → ℂ) : 0 ≤ var p f := sub_nonneg.mpr (p.jensen f)

/-- The raw second moment bounds the variance. -/
lemma var_le (p : Draw X) (f : X → ι → ℂ) : var p f ≤ p.E (fun x => N₂ (f x)) :=
  sub_le_self _ (sq_nonnegative _)

/-- Separate variance from the squared offset of the center. -/
lemma var_spread (p : Draw X) (f : X → ι → ℂ) (v : ι → ℂ) :
    p.spread f v = var p f + N₂ (p.mean f-v) := by
  rw [Draw.spread_eq,var,sq_sub]
  ring

/-- The mean minimizes mean square distance. -/
lemma var_at (p : Draw X) (f : X → ι → ℂ) (v : ι → ℂ) : var p f ≤ p.spread f v := by
  rw [var_spread]
  exact le_add_of_nonneg_right (sq_nonnegative _)

omit [Fintype ι] in
/-- The real and imaginary parts of a vector mean are coordinate means. -/
lemma mean_coords (p : Draw X) (f : X → ι → ℂ) (i : ι) :
    (p.mean f i).re = p.E (fun x => (f x i).re) ∧
    (p.mean f i).im = p.E (fun x => (f x i).im) := by
  simp [Draw.mean,Draw.E,Finset.sum_apply,Complex.real_smul]

/-- Decompose vector variance into real and imaginary scalar variances. -/
lemma var_coords (p : Draw X) (f : X → ι → ℂ) :
    var p f = ∑ i, (variance p (fun x => (f x i).re) + variance p (fun x => (f x i).im)) := by
  simp only [var,sq_coords,p.sum,p.add,(mean_coords ..).1,(mean_coords ..).2,
    ← sum_sub_distrib,variance]
  exact sum_congr rfl fun i _ => by ring

namespace Coupled
variable (h : Coupled p q μ s)
include h

/-- Transposing the joint draw preserves its correlation bound. -/
lemma swap : Coupled q p (μ.map Prod.swap) s := by
  constructor
  · intro f
    exact (μ.map_E _ _).trans (h.right f)
  · intro f
    exact (μ.map_E _ _).trans (h.left f)
  · intro f g a ha
    have k := h.cov g f a⁻¹ (inv_pos.mpr ha)
    simp only [inv_inv] at k
    rw [Draw.map_E,show (fun z : X × Y => f z.swap.1 * g z.swap.2) =
      (fun z => g z.1*f z.2) by funext z; exact mul_comm ..,mul_comm (q.E f),add_comm]
    exact k

/-- Vector version, proved by adding real coordinate inequalities. -/
theorem corr (f : X → ι → ℂ) (g : Y → ι → ℂ) {a : ℝ} (ha : 0 < a) :
    2*|μ.E (fun z => ip (f z.1) (g z.2)) - ip (p.mean f) (q.mean g)| ≤
      s*(a*var p f+a⁻¹*var q g) := by
  simp only [real_pair,μ.sum,μ.add,(mean_coords ..).1,(mean_coords ..).2,
    var_coords,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  linarith only [h.cov (fun x => (f x i).re) (fun y => (g y i).re) a ha,
    h.cov (fun x => (f x i).im) (fun y => (g y i).im) a ha]

end Coupled

end

/-! Moments of one local family of projections
and its supported one-question vector (sec:moving). -/
section
open scoped MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 1000000

variable {X ι : Type} [Fintype X] [Fintype ι]

/-- One question indexes one projection and a vector supported on it. -/
structure Family (p : Draw X) (ι : Type) [Fintype ι] where
  P : X → Op ι
  U : X → ι → ℂ
  orth : ∀ x, Orth (P x)
  fixed : ∀ x, P x *ᵥ U x = U x

omit [Fintype ι] in
/-- Means preserve vector differences. -/
lemma mean_diff (p : Draw X) (u v : X → ι → ℂ) :
    p.mean (fun x => u x-v x) = p.mean u-p.mean v := by
  simp only [Draw.mean,smul_sub,sum_sub_distrib]

omit [Fintype ι] in
/-- A constant vector equals its mean. -/
lemma mean_const (p : Draw X) (v : ι → ℂ) : p.mean (fun _ => v) = v := by
  rw [Draw.mean,← sum_smul,p.total,one_smul]

namespace Family
variable {p : Draw X} (L : Family p ι) (a : ι → ℂ)

/-- Mean operator of the local projection family. -/
def M := mix p.w L.P

/-- Project a fixed vector at one prompt. -/
def applied (x : X) := L.P x *ᵥ a

/-- Component outside the range at the prompt. -/
def outside (x : X) := a-L.applied a x

/-- Difference between the supported vector and the projected center. -/
def residual (x : X) := L.U x-L.applied a x

/-- Projecting then averaging gives the mean operator applied to the vector. -/
lemma mean_applied : p.mean (L.applied a) = L.M *ᵥ a := by
  simp only [Draw.mean,applied,M,mix,sum_mulVec,smul_mulVec]

/-- The mean exterior component uses the complementary mean operator. -/
lemma mean_outside : p.mean (L.outside a) = a-L.M *ᵥ a := by
  unfold outside
  rw [mean_diff,mean_const,L.mean_applied]

/-- Mean residual as a difference of two means. -/
lemma mean_residual : p.mean (L.residual a) = p.mean L.U-L.M *ᵥ a := by
  unfold residual
  rw [mean_diff,L.mean_applied]

/-- Expected energy of projected copies of a fixed vector. -/
lemma energy : p.E (fun x => N₂ (L.applied a x)) = ip a (L.M *ᵥ a) := by
  rw [← L.mean_applied,p.mean_ip]
  exact p.cong fun x => (L.orth x).energy a

/-- Expected energy outside the local ranges. -/
lemma external : p.E (fun x => N₂ (L.outside a x)) = ip a (a-L.M *ᵥ a) := by
  have h (x) : N₂ (L.outside a x) = N₂ a-N₂ (L.applied a x) := (L.orth x).complement a
  simp only [h,p.sub,p.const,L.energy,ip_sub_r,ip_self]

/-- The mean complement has nonnegative quadratic form. -/
lemma outside_nn : 0 ≤ ip a (a-L.M *ᵥ a) := by
  rw [← L.external]
  exact p.nn fun x => sq_nonnegative _

/-- Decompose the spread into residual and exterior energies. -/
lemma spread_eq : p.E (fun x => N₂ (L.residual a x)) + ip a (a-L.M *ᵥ a) =
    p.spread L.U a := by
  have h (x) : ip (L.U x) (L.applied a x) = ip (L.U x) a :=
    (L.orth x).reduce _ _ (L.fixed x)
  simp only [residual,Draw.spread,sq_sub,h,p.sub,p.add,p.scale,p.const,L.energy,
    ip_sub_r,ip_self]
  ring

/-- Residual energy costs at most the full spread. -/
lemma residual_le : p.E (fun x => N₂ (L.residual a x)) ≤ p.spread L.U a := by
  rw [← L.spread_eq]
  exact le_add_of_nonneg_right (L.outside_nn a)

/-- Exterior energy costs at most the full spread. -/
lemma external_le : ip a (a-L.M *ᵥ a) ≤ p.spread L.U a := by
  rw [← L.spread_eq]
  exact le_add_of_nonneg_left (p.nn fun x => sq_nonnegative _)

/-- Variance formula for the projected copies. -/
lemma var_applied : var p (L.applied a) = ip a (L.M *ᵥ a)-N₂ (L.M *ᵥ a) := by
  rw [var,L.energy,L.mean_applied]

/-- Taking the complementary projections leaves variance unchanged. -/
lemma var_outside : var p (L.outside a) = var p (L.applied a) := by
  rw [var,L.external,L.mean_outside,L.var_applied,sq_sub,ip_sub_r,ip_self]
  ring

/-- Exterior energy bounds the variance of projected copies. -/
lemma var_applied_le : var p (L.applied a) ≤ ip a (a-L.M *ᵥ a) := by
  rw [← L.var_outside,← L.external]
  exact var_le ..

/-- The mean exterior vector costs at most the exterior energy. -/
lemma jensen_outside : N₂ (a-L.M *ᵥ a) ≤ ip a (a-L.M *ᵥ a) := by
  have h := p.jensen (L.outside a)
  rwa [L.external,L.mean_outside] at h

/-- The mean projection operator is self-adjoint. -/
lemma hermitian : L.Mᴴ = L.M := by
  simp only [M,mix,conjTranspose_sum,conjTranspose_smul,star_trivial,(L.orth _).star]

/-- The mean is an effect and may have kernel. -/
lemma contraction [DecidableEq ι] : 0 ≤ L.M ∧ L.M ≤ 1 := by
  have h (x : X) : gram (L.P x) = L.P x := by rw [Bridge.gram,(L.orth x).star,(L.orth x).sq]
  have he (x : X) : 0 ≤ L.P x :=
    (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq (h x)
  have hl (x : X) : L.P x ≤ 1 := by
    have hh := (posSemidef_conjTranspose_mul_self (1 - L.P x)).nonneg
    rw [conjTranspose_sub,conjTranspose_one,(L.orth x).star,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,(L.orth x).sq,sub_self,sub_zero] at hh
    exact sub_nonneg.mp hh
  refine ⟨mix_nn p.pos L.P he,?_⟩
  calc
    _ ≤ ∑ x, p.w x • (1 : Op ι) :=
      sum_le_sum fun x _ => smul_le_smul_of_nonneg_left (hl x) (p.pos x)
    _ = _ := by rw [← sum_smul,p.total,one_smul]

end Family

end

/-! Dinur/paper/costmoving.tex, shifted inverses. Bound their inner
products by completing squares against the supported question vector (sec:moving). -/
set_option maxHeartbeats 1100000

variable {X ι : Type} [Fintype X] [Fintype ι] {s : ℝ}

/-- Fraction of the complement added in regularizing the operator. -/
def coefficient (s : ℝ) := (1+s)⁻¹*s

/-- The smoothing fraction lies between zero and its shift parameter. -/
lemma coeff_bounds (hs : 0 ≤ s) : 0 ≤ coefficient s ∧ coefficient s ≤ s := by
  unfold coefficient
  have h : 0 < 1+s := by positivity
  exact ⟨by positivity,mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (by linarith))⟩

variable [DecidableEq ι]

/-- Separate the smoothed action into the original and complementary actions. -/
lemma smooth_action (P : Op ι) (hs : 0 ≤ s) (x : ι → ℂ) :
    smooth s P *ᵥ x = P *ᵥ x + coefficient s • (x-P *ᵥ x) := by
  have e : (1+s)⁻¹ = 1-coefficient s := by
    unfold coefficient
    have hn : 0 < 1+s := by positivity
    field_simp
    ring
  rw [smooth,smul_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_add,smul_smul,e,
    sub_smul,one_smul,smul_sub]
  rw [← e]
  change _ + coefficient s • x = _
  abel

/-- Express the remaining gap after smoothing as a scaled complement. -/
lemma smooth_gap (P : Op ι) (hs : 0 ≤ s) (x : ι → ℂ) :
    x-smooth s P *ᵥ x = (1+s)⁻¹ • x-P *ᵥ ((1+s)⁻¹ • x) := by
  have e : 1-coefficient s = (1+s)⁻¹ := by
    unfold coefficient
    have hn : 0 < 1+s := by positivity
    field_simp
    ring
  rw [smooth_action _ hs,Matrix.mulVec_smul,← smul_sub,← e,sub_smul,one_smul]
  abel

/-- Write smoothing as the normalized sum of the original operator and a scalar shift. -/
lemma resolve (P : Op ι) (s : ℝ) (x : ι → ℂ) :
    smooth s P *ᵥ x = P *ᵥ ((1+s)⁻¹ • x) + s • ((1+s)⁻¹ • x) := by
  rw [smooth,smul_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_add,
    Matrix.mulVec_smul,smul_comm s]

namespace Family
variable {p : Draw X} (L : Family p ι) {a : ι → ℂ}

/-- Bound the pairing with a resolved mean by the raw second moment. -/
lemma support (hs : 0 ≤ s) (h : smooth s L.M *ᵥ a = p.mean L.U) :
    ip (p.mean L.U) a ≤ p.E (fun x => N₂ (L.U x)) := by
  have he := L.external_le a
  rw [Draw.spread_eq,ip_sub_r,ip_self] at he
  have hf : ip a (p.mean L.U) = ip a (L.M *ᵥ a) +
      coefficient s * ip a (a-L.M *ᵥ a) := by
    rw [← h,smooth_action _ hs,ip_add_r,ip_smul_r]
  rw [ip_sym a (p.mean L.U)] at hf
  linarith only [he,hf,mul_nonneg (coeff_bounds hs).1 (L.outside_nn a)]

omit [DecidableEq ι] in
/-- Resolving the mean produces projected copies with no greater variance. -/
lemma variance_resolved (hs : 0 ≤ s) (he : L.M *ᵥ a+s • a = p.mean L.U) :
    var p (L.applied a) ≤ var p L.U := by
  have h := var_nn p (L.residual a)
  have h₁ := L.spread_eq a
  rw [var,L.mean_residual] at h
  rw [Draw.spread_eq] at h₁
  rw [L.var_applied,var]
  rw [← he,sq_sub] at h
  rw [← he,ip_add_l,ip_smul_l,ip_self] at h₁
  rw [ip_add_l,ip_smul_l,ip_self] at h
  have z := mul_nonneg hs (L.outside_nn a)
  rw [ip_sub_r,ip_self] at z h₁
  rw [← he]
  rw [ip_sym (L.M *ᵥ a) a] at h₁
  linarith only [z,h,h₁]

/-- The spread controls the squared displacement induced by regularization. -/
lemma movement (hs : 0 ≤ s) (v : ι → ℂ) :
    N₂ (smooth s L.M *ᵥ v-L.M *ᵥ v) ≤ s^2 * p.spread L.U v := by
  rw [smooth_action _ hs,add_sub_cancel_left,sq_scale]
  exact mul_le_mul (pow_le_pow_left₀ (coeff_bounds hs).1 (coeff_bounds hs).2 2)
    ((L.jensen_outside v).trans (L.external_le v)) (sq_nonnegative _) (sq_nonneg _)

end Family

end

/-! Dinur/paper/costmoving.tex, exterior lower estimate. Use a square
with a prescribed shifted inverse and two correlation inequalities (sec:moving). -/
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s : ℝ}

/-- The two families commute across players, at every pair of prompts. -/
def Opposite (L : Family p ι) (R : Family q ι) : Prop :=
  ∀ x y, L.P x*R.P y = R.P y*L.P x

variable {L : Family p ι} {R : Family q ι}

/-- Commutation across the two families is symmetric. -/
lemma Opposite.symm (h : Opposite L R) : Opposite R L := fun y x => (h x y).symm

/-- A left projection commutes with taking the right exterior component. -/
lemma Opposite.external (h : Opposite L R) (x : X) (y : Y) (a : ι → ℂ) :
    R.outside (L.applied a x) y = L.P x *ᵥ R.outside a y := by
  simp only [Family.outside,Family.applied,mulVec_sub,mulVec_mulVec,h x y]

/-- Use a trial vector in the exterior square to lower-bound leakage. -/
lemma Opposite.lower (h : Opposite L R) (x : X) (y : Y) (a : ι → ℂ) :
    2*ip (L.U x) (R.outside a y) - ip (L.applied a x) (R.outside a y) ≤
      N₂ (R.outside (L.U x) y) := by
  have z := sq_nonnegative (R.outside (L.U x) y - R.outside (L.applied a x) y)
  have e (b c : ι → ℂ) : ip (R.outside b y) (R.outside c y) = ip b (R.outside c y) := by
    have ht : R.P y *ᵥ R.outside c y = 0 := by
      unfold Family.outside Family.applied
      rw [mulVec_sub,(R.orth y).applied,sub_self]
    change ip (b-R.P y *ᵥ b) _ = _
    rw [ip_sub_l,ip_adj,(R.orth y).star,ht]
    simp [ip]
  have f (b : ι → ℂ) (hb : L.P x *ᵥ b = b) :
      ip b (R.outside (L.applied a x) y) = ip b (R.outside a y) := by
    rw [h.external,(L.orth x).reduce _ _ hb]
  rw [sq_sub,← ip_self (R.outside (L.applied a x) y),e,e,
    f (L.applied a x) ((L.orth x).applied a),f (L.U x) (L.fixed x)] at z
  linarith only [z]

/-- The two covariance errors cost three halves times the same Young bound. One part is absorbed
exactly by the regularizer. -/
lemma Opposite.dual (h : Opposite L R) (w : Coupled p q μ s) (hs : 0 ≤ s)
    (a : ι → ℂ) (ha : L.M *ᵥ a + s • a = p.mean L.U) :
    ip (p.mean L.U) (a-R.M *ᵥ a) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) + 9/4*s*var p L.U := by
  have e := μ.mono fun z => h.lower z.1 z.2 a
  rw [μ.sub,μ.scale] at e
  have hu := w.corr L.U (R.outside a) (by norm_num : (0:ℝ) < 3/2)
  have hp := w.corr (L.applied a) (R.outside a) (by norm_num : (0:ℝ) < 3/2)
  rw [L.mean_applied] at hp
  rw [R.mean_outside,R.var_outside] at hu hp
  have t : ip (p.mean L.U) (a-R.M *ᵥ a) =
      ip (L.M *ᵥ a) (a-R.M *ᵥ a) + s*ip a (a-R.M *ᵥ a) := by
    rw [← ha,ip_add_l,ip_smul_l]
  have ku := (neg_le_abs _).trans (le_div_iff₀' (by norm_num : (0:ℝ) < 2) |>.mpr hu)
  have kp := (le_abs_self _).trans (le_div_iff₀' (by norm_num : (0:ℝ) < 2) |>.mpr hp)
  linarith only [ku,kp,e,t,mul_le_mul_of_nonneg_left (L.variance_resolved hs ha) hs,
    mul_le_mul_of_nonneg_left (R.var_applied_le a) hs]

/-- One of the two terms on the right of eq:ext. -/
theorem Opposite.leakage [DecidableEq ι] (h : Opposite L R)
    (w : Coupled p q μ s) (hs : 0 ≤ s) (a : ι → ℂ)
    (ha : smooth s L.M *ᵥ a = p.mean L.U) :
    ip (p.mean L.U) (a-smooth s R.M *ᵥ a) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) + 9/4*s*var p L.U := by
  rw [smooth_gap _ hs]
  rw [resolve] at ha
  exact h.dual w hs _ ha

end MIPStar.GapFormal.Moving

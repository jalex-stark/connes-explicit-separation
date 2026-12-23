import Connes.HalfGap.Base
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Regularize the exact one-image cost and pay the doubled covariance error. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip
variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι} [DecidableEq ι]
variable (h : Shift t s σ) (op : Opposite L R)
include h op

lemma regular (C : ι → ℂ) :
    alt C (L.M *ᵥ C) (R.M *ᵥ C) ≤
      alt C (smooth σ L.M *ᵥ C) (smooth σ R.M *ᵥ C)+
        coefficient σ*(RI C (L.O C)+RI C (R.O C)) := by
  have hc := (coeff_bounds h.shift.le).1
  have he : 0 ≤ 4*coefficient σ - 2*coefficient σ^2 := by
    linarith only [hc,pow_two (coefficient σ),mul_le_of_le_one_right hc h.small]
  have hp := mul_nonneg he (op.means_out C)
  simp only [alt,Family.O,smooth_action _ h.shift.le,ip_add_l,ip_add_r,ip_smul_l,ip_smul_r,
    ip_sub_l,ip_sub_r,ip_sym (L.M *ᵥ C) C] at hp ⊢
  linarith only [hp]

theorem interior (b : coefficient σ+s ≤ t*s) (w : Coupled p q μ s) (C : ι → ℂ) :
    2*t*μ.E (fun z => RI (L.residual C z.1) (R.residual C z.2)) +
      μ.E (fun z => alt C (L.applied C z.1) (R.applied C z.2)) ≤
    2*t*RI (p.mean L.U-smooth σ L.M *ᵥ C) (q.mean R.U-smooth σ R.M *ᵥ C) +
      alt C (smooth σ L.M *ᵥ C) (smooth σ R.M *ᵥ C) +
      t*s*spread L R C := by
  have h₁ := w.ip_upper (L.residual C) (R.residual C)
  rw [L.mean_residual,R.mean_residual] at h₁
  have h₂ := w.ip_lower (L.applied C) (R.applied C)
  rw [L.mean_applied,R.mean_applied] at h₂
  have h₃ := h.shift_cross op C
  have h₄ := regular h op C
  rw [← L.split_variance,← R.split_variance] at h₄
  have h₅ := mul_le_mul_of_nonneg_right b
    (add_nonneg (var_nn p (L.applied C)) (var_nn q (R.applied C)))
  unfold alt at h₄ ⊢
  rw [μ.sub,μ.add,μ.scale,w.left (fun x => RI C (L.applied C x)),
    w.right (fun y => RI C (R.applied C y)),← p.mean_ip,← q.mean_ip,
    L.mean_applied,R.mean_applied,spread,← L.four_parts,← R.four_parts]
  unfold Family.A at h₃ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (zero_lt_one.trans h.slope).le,h₂,h₃,h₄,h₅]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Keep the negative square in the two versions of the motion argument. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip
variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι} [DecidableEq ι]
variable {Z : X → Y → ι → ℂ} {a b C : ι → ℂ}

/-- The two exterior costs, with or without a compatible default report. -/
def border (tight : Bool) (C A B : ι → ℂ) :=
  if tight then alt C A B else N₂ C-RI A B

def permitted (tight : Bool) (P Q : Op ι) (t k c : ℝ) (u v a b C : ι → ℂ) :=
  if tight then Feasible P Q t k c u v a b C else
    Moving.Feasible P Q t k c u v a b C

def remaining (tight : Bool) (L : Family p ι) (R : Family q ι)
    (Z : X → Y → ι → ℂ) (C : ι → ℂ) (t : ℝ) (z : X × Y) :=
  t*Moving.inside L R z.1 z.2 (Z z.1 z.2) +
    2*t*RI (L.residual C z.1) (R.residual C z.2) +
      border tight C (L.applied C z.1) (R.applied C z.2)
variable {tight : Bool}
  (h : Shift t s σ) (op : Opposite L R) (w : Coupled p q μ s)
  (hz : ∀ x y, Moving.joint L R x y *ᵥ Z x y = Z x y)
  (ha : smooth σ L.M *ᵥ a = p.mean L.U) (hb : smooth σ R.M *ᵥ b = q.mean R.U)
  (e : permitted tight (smooth σ L.M) (smooth σ R.M) t k c (p.mean L.U) (q.mean R.U) a b C)

include h op w in
lemma combined (hu : tight = true → coefficient σ+s ≤ t*s) (C : ι → ℂ) :
    2*t*μ.E (fun z => RI (L.residual C z.1) (R.residual C z.2)) +
      μ.E (fun z => border tight C (L.applied C z.1) (R.applied C z.2)) ≤
    2*t*RI (p.mean L.U-smooth σ L.M *ᵥ C) (q.mean R.U-smooth σ R.M *ᵥ C) +
      border tight C (smooth σ L.M *ᵥ C) (smooth σ R.M *ᵥ C) +
      t*s*spread L R C := by
  cases tight
  · exact h.interior op w C
  · exact interior h op (hu rfl) w C

include e in
theorem both_bounds :
    2*t*RI (p.mean L.U-smooth σ L.M *ᵥ C) (q.mean R.U-smooth σ R.M *ᵥ C) +
      border tight C (smooth σ L.M *ᵥ C) (smooth σ R.M *ᵥ C) ≤
        k*(RI (p.mean L.U) (a-smooth σ R.M *ᵥ a)+RI (q.mean R.U) (b-smooth σ L.M *ᵥ b)) ∧
    N₂ (C-center L R) ≤
      c*((RI (p.mean L.U) a + RI (q.mean R.U) b)/2 - N₂ (center L R)) := by
  cases tight <;> exact e

include h op w hz ha hb e in
theorem movement (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hu : tight = true → coefficient σ+s ≤ t*s) :
    μ.E (remaining tight L R Z C t) ≤
      tiltedH t k c s σ*d L R μ Z+(t-k)*dIn L R μ Z ∧
      N₂ (C-center L R) ≤ c*(Moving.total L R/2) := by
  have ht := (zero_lt_one.trans h.slope).le
  have h₁ := mul_le_mul_of_nonneg_left (h.exterior op w hz ha hb) hk
  have h₂ := combined h op w hu C
  have h₃ : N₂ (C-center L R) ≤ c*(Moving.total L R/2) := by
    rw [Moving.total_eq]
    refine (both_bounds e).2.trans (mul_le_mul_of_nonneg_left ?_ hc)
    linarith only [L.support h.shift.le ha,R.support h.shift.le hb]
  have h₄ := mul_le_mul_of_nonneg_left
    (show spread L R C ≤ (1+c)*Moving.total L R by rw [spread_eq]; linarith only [h₃])
    (mul_nonneg ht h.positive.le)
  have h₅ : (t*s*(1+c)+k*(s^2/σ))*Moving.total L R ≤
      2*(t*s*(1+c)+k*(s^2/σ))/(1-s)*d L R μ Z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h.less)]
    have hs := h.positive
    have hv := h.shift
    unfold d
    linarith only [mul_le_mul_of_nonneg_left (Moving.covered L R w hs.le Z)
      (show 0 ≤ t*s*(1+c)+k*(s^2/σ) by positivity)]
  refine ⟨?_,h₃⟩
  unfold remaining tiltedH dIn
  unfold dIn at h₁
  rw [Draw.add,Draw.add,Draw.scale,Draw.scale]
  linarith only [h₁,h₂,h₄,h₅,(both_bounds e).1]

end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Both exterior reserves for a comparison on commuting images. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip
variable {ι : Type} [Fintype ι] {P Q J : Op ι} {tight : Bool}

/-- Only mixed-distribution comparisons use the default on the exterior of both images. -/
structure Test (tight : Bool) (P Q J : Op ι) : Prop where
  left : Orth P
  right : Orth Q
  both : P*Q = Q*P
  cut : Orth J
  pc : P*J = J*P
  qc : Q*J = J*Q
  zero : tight = true → ∀ C, J *ᵥ (C-P *ᵥ C-(Q *ᵥ C-(P*Q) *ᵥ C)) = 0

namespace Test
variable (h : Test tight P Q J)
include h

lemma joint_comm : (P*Q)*J = J*(P*Q) := by
  rw [Matrix.mul_assoc,h.qc,← Matrix.mul_assoc,h.pc,Matrix.mul_assoc]

lemma joint_ip (C : ι → ℂ) : RI (P *ᵥ C) (Q *ᵥ C) = N₂ ((P*Q) *ᵥ C) := by
  rw [(h.left.joint h.right h.both).energy,ip_adj,h.left.star,mulVec_mulVec]

lemma reserve (C : ι → ℂ) :
    N₂ (J *ᵥ C) ≤ N₂ (J *ᵥ ((P*Q) *ᵥ C)) + border tight C (P *ᵥ C) (Q *ᵥ C) := by
  have hr := h.left.joint h.right h.both
  have e : N₂ (J *ᵥ (C-(P*Q) *ᵥ C)) =
      N₂ (J *ᵥ C)-N₂ (J *ᵥ ((P*Q) *ᵥ C)) := by
    rw [mulVec_sub,mulVec_mulVec,← h.joint_comm,← mulVec_mulVec,hr.complement]
  suffices N₂ (J *ᵥ (C-(P*Q) *ᵥ C)) ≤ border tight C (P *ᵥ C) (Q *ᵥ C) by
    linarith only [this,e]
  cases ht : tight
  · rw [border,if_neg (by decide),h.joint_ip,← hr.complement]
    exact h.cut.contract _
  · have ez : J *ᵥ (C-(P*Q) *ᵥ C) =
        J *ᵥ (P *ᵥ C-(P*Q) *ᵥ C+(Q *ᵥ C-(P*Q) *ᵥ C)) := by
      apply sub_eq_zero.mp
      rw [← mulVec_sub]
      convert h.zero ht C using 2
      abel
    have hp : P *ᵥ ((P*Q) *ᵥ C) = (P*Q) *ᵥ C := by
      rw [mulVec_mulVec,← Matrix.mul_assoc,h.left.sq]
    have hq : Q *ᵥ ((P*Q) *ᵥ C) = (P*Q) *ᵥ C := by
      rw [h.both,mulVec_mulVec,← Matrix.mul_assoc,h.right.sq]
    rw [ez]
    refine (h.cut.contract _).trans_eq ?_
    simp only [border,if_true,alt,sq_plus,sq_sub,ip_sub_l,ip_sub_r,ip_self,
      h.joint_ip,ip_sym ((P*Q) *ᵥ C) (Q *ᵥ C)]
    rw [ip_adj,h.left.star,hp,ip_adj,h.right.star,hq,h.left.energy,h.right.energy,
      hr.energy]
    ring
end Test
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Complete the moving estimate in the projected disagreement vector. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip
variable {ι : Type} [Fintype ι] {P Q J : Op ι} {tight : Bool}

/-- Retain the second square after expanding the two residuals. -/
lemma leftover (a b n : ι → ℂ) :
    N₂ n + N₂ (n-(a+b)) = N₂ a + N₂ b + 2*RI (n-a) (n-b) := by
  rw [sq_sub,sq_plus,ip_add_r,ip_sub_l,ip_sub_r,ip_sub_r,ip_self,ip_sym a n]
  ring

lemma complete_move {t : ℝ} (ht : 1 < t) (z s n : ι → ℂ) :
    N₂ (z-n) ≤ t*(N₂ n+N₂ (n-s)) +
      2*t/(2*t-1)*(N₂ z-RI z s) - (t-1)*t/(2*t-1)*N₂ s := by
  have e := sq_nonnegative ((2*t-1) • n+z-t • s)
  rw [sq_sub,sq_plus,sq_scale,sq_scale,ip_add_l,ip_smul_l,ip_smul_l,
    ip_smul_r,ip_smul_r,ip_sym n z] at e
  have h : 0 < 2*t-1 := by linarith
  rw [sq_sub,sq_sub]
  field_simp
  linarith only [e]
variable {X Y : Type} [Fintype X] [Fintype Y]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι} [DecidableEq ι]
variable (Z : X → Y → ι → ℂ) (x : X) (y : Y)

/-- Sum of the displacements inside the common image. -/
def two (L : Family p ι) (R : Family q ι) :=
  Moving.joint L R x y *ᵥ (Z x y-L.U x)+Moving.joint L R x y *ᵥ (Z x y-R.U y)

omit [DecidableEq ι] in
theorem move_point (op : Opposite L R) (h : Test tight (L.P x) (R.P y) J)
    (hz : Moving.joint L R x y *ᵥ Z x y = Z x y) (ht : 1 < t) (C : ι → ℂ) :
    let z := J *ᵥ Z x y
    let v := J *ᵥ two Z x y L R
    N₂ (J *ᵥ C) ≤ remaining tight L R Z C t (x,y) +
      2*t/(2*t-1)*(N₂ z-RI z v) - (t-1)*t/(2*t-1)*N₂ v := by
  let T := Moving.joint L R x y
  let n := T *ᵥ (Z x y-C)
  have en : J *ᵥ (T *ᵥ C) = J *ᵥ Z x y-J *ᵥ n := by
    unfold n
    rw [mulVec_sub,show T *ᵥ Z x y = _ from hz,mulVec_sub,sub_sub_cancel]
  have e := complete_move ht (J *ᵥ Z x y) (J *ᵥ two Z x y L R) (J *ᵥ n)
  rw [← en,← mulVec_sub] at e
  have r : N₂ n + N₂ (n-two Z x y L R) = Moving.inside L R x y (Z x y) +
      2*RI (L.residual C x) (R.residual C y) := by
    unfold n T two Moving.inside
    rw [leftover,← mulVec_sub,← mulVec_sub,sub_sub_sub_cancel_left,
      sub_sub_sub_cancel_left,op.residual_cross]
  have f := h.reserve C
  change N₂ (J *ᵥ C) ≤ N₂ (J *ᵥ (T *ᵥ C)) + _ at f
  have d := mul_le_mul_of_nonneg_left
    (add_le_add (h.cut.contract n) (h.cut.contract (n-two Z x y L R))) (by linarith : 0 ≤ t)
  rw [r] at d
  simp only [remaining,Family.applied]
  linarith only [f,e,d]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Rill stack comparison for one pair with its actual disagreement projector. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip
variable {ι : Type} [Fintype ι] {P Q J : Op ι} {tight : Bool} {Z U V : ι → ℂ}

namespace Test
variable (h : Test tight P Q J) (hz : (P*Q) *ᵥ Z = Z)
  (hu : P *ᵥ U = U) (hv : Q *ᵥ V = V)
include h hz hu hv

lemma diagram : P *ᵥ (Z-U) = Z-U ∧ Q *ᵥ (Z-V) = Z-V := by
  have hl : P *ᵥ Z = Z := by
    rw [← hz,← mulVec_mulVec,h.left.applied]
  have hr : Q *ᵥ Z = Z := by
    rw [← hz,h.both,← mulVec_mulVec,h.right.applied]
  rw [mulVec_sub,mulVec_sub,hl,hr,hu,hv]
  exact ⟨rfl,rfl⟩

lemma total_distance :
    let x := (P*Q) *ᵥ (Z-U)
    let y := (P*Q) *ᵥ (Z-V)
    N₂ (U-V) + N₂ (x+y) = N₂ (Z-U)+N₂ (Z-V)+(N₂ x+N₂ y) := by
  have e := h.diagram hz hu hv
  dsimp only
  rw [sq_plus,h.left.cross h.right _ _ h.both e.1 e.2,
    show U-V = Z-V-(Z-U) by abel,sq_sub,ip_sym (Z-V)]
  ring

lemma resolved :
    let x := (P*Q) *ᵥ (Z-U)
    let y := (P*Q) *ᵥ (Z-V)
    RI (J *ᵥ U) (J *ᵥ V) = N₂ (J *ᵥ Z)-RI (J *ᵥ Z) (J *ᵥ (x+y)) +
      RI (J *ᵥ x) (J *ᵥ y) := by
  have hl : P *ᵥ (J *ᵥ U) = J *ᵥ U := by rw [mulVec_mulVec,h.pc,← mulVec_mulVec,hu]
  have hr : Q *ᵥ (J *ᵥ V) = J *ᵥ V := by rw [mulVec_mulVec,h.qc,← mulVec_mulVec,hv]
  dsimp only
  rw [← h.left.cross h.right _ _ h.both hl hr]
  have ej (W : ι → ℂ) : (P*Q) *ᵥ (J *ᵥ W) = J *ᵥ ((P*Q) *ᵥ W) := by
    rw [mulVec_mulVec,h.joint_comm,← mulVec_mulVec]
  simp only [ej,mulVec_add,mulVec_sub,hz,ip_sub_l,ip_sub_r,ip_add_r,ip_self,
    ip_sym (J *ᵥ ((P*Q) *ᵥ U)) (J *ᵥ Z)]
  ring

/-- The comparison is paid together with a multiple of the full distance. -/
theorem stack_point [DecidableEq ι] {a : ℝ} (ha : 0 ≤ a) :
    let x := (P*Q) *ᵥ (Z-U)
    let y := (P*Q) *ᵥ (Z-V)
    let v := J *ᵥ (x+y)
    let B := N₂ ((1-J) *ᵥ (U-V)) + N₂ (J *ᵥ U) + N₂ (J *ᵥ V)
    B/2 + a/2*N₂ (U-V) ≤ (1+a)/2*(N₂ (Z-U)+N₂ (Z-V)+(N₂ x+N₂ y)) +
      (N₂ (J *ᵥ Z)-RI (J *ᵥ Z) v)-(1+2*a)/4*N₂ v := by
  let x := (P*Q) *ᵥ (Z-U)
  let y := (P*Q) *ᵥ (Z-V)
  have el : 4*RI (J *ᵥ x) (J *ᵥ y) ≤ N₂ (J *ᵥ (x+y)) := by
    rw [mulVec_add,sq_plus]
    have f := sq_nonnegative (J *ᵥ x-J *ᵥ y)
    rw [sq_sub] at f
    linarith only [f]
  have ee := h.total_distance hz hu hv
  have er := h.resolved hz hu hv
  dsimp only at ee er ⊢
  rw [sub_mulVec,one_mulVec,h.cut.complement,mulVec_sub,sq_sub (J *ᵥ U),er,← ee]
  unfold x y at el
  have ec := mul_le_mul_of_nonneg_left (h.cut.contract (x+y)) (add_nonneg zero_le_one ha)
  unfold x y at ec
  linarith only [el,ec]
end Test
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Firth charge on the full question image and its homogeneous determinant. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip
variable {ι : Type} [Fintype ι] {P Q J : Op ι} {tight : Bool} {Z U V : ι → ℂ}

/-- Complete the two scalar squares directly on the vector space. -/
lemma shield_core (x y z : ι → ℂ) {a δ : ℝ} (hd : 1 < δ)
    (h : 0 < δ*(δ-1)-a^2) :
    N₂ (z-x)+a*N₂ (x-y) ≤ (a+δ)*(N₂ x+N₂ y)+(1+δ/(δ*(δ-1)-a^2))*N₂ z := by
  let d := δ*(δ-1)-a^2
  have p := sq_nonnegative (d • x+δ • z)
  have q := mul_nonneg h.le (sq_nonnegative (δ • y+a • x))
  rw [sq_plus,sq_scale,sq_scale,ip_smul_l,ip_smul_r,ip_sym x z] at p
  rw [sq_plus,sq_scale,sq_scale,ip_smul_l,ip_smul_r,ip_sym y x] at q
  rw [sq_sub,sq_sub]
  field_simp
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans hd)
  unfold d at p
  linarith only [p,q]

namespace Test
variable (h : Test tight P Q J) (hz : (P*Q) *ᵥ Z = Z)
  (hu : P *ᵥ U = U) (hv : Q *ᵥ V = V)
include h hz hu hv

theorem shield_point {a δ : ℝ} (ha : 0 ≤ a) (hd : 1 < δ) (det : 0 < δ*(δ-1)-a^2) :
    let x := (P*Q) *ᵥ (Z-U)
    let y := (P*Q) *ᵥ (Z-V)
    N₂ (Q *ᵥ (J *ᵥ U))+a*N₂ (Q *ᵥ (U-V)) ≤
      a*(N₂ (Z-U)+N₂ (Z-V))+δ*(N₂ x+N₂ y)+(1+δ/(δ*(δ-1)-a^2))*N₂ (J *ᵥ Z) := by
  let x := (P*Q) *ᵥ (Z-U)
  let y := (P*Q) *ᵥ (Z-V)
  have eq : Q *ᵥ (J *ᵥ U) = J *ᵥ (J *ᵥ Z-x) := by
    unfold x
    have eq₁ : (P*Q) *ᵥ U = Q *ᵥ U := by rw [h.both,← mulVec_mulVec,hu]
    rw [mulVec_sub (P*Q),hz,eq₁,mulVec_mulVec,h.qc,← mulVec_mulVec,
      mulVec_sub,h.cut.applied,mulVec_sub,sub_sub_cancel]
  have he := h.cut.contract (J *ᵥ Z-x)
  rw [← eq] at he
  have e := h.total_distance hz hu hv
  dsimp only at e ⊢
  have r : N₂ (U-V) + (N₂ x+N₂ y) =
      N₂ (Z-U)+N₂ (Z-V)+N₂ (x-y) := by
    change N₂ (U-V)+N₂ (x+y) = _ at e
    rw [sq_plus] at e
    rw [sq_sub x]
    unfold x y at *
    linarith only [e]
  have f := mul_le_mul_of_nonneg_left
    ((add_le_add_left (h.right.contract (U-V)) (N₂ x+N₂ y)).trans_eq r) ha
  have c := shield_core x y (J *ᵥ Z) hd det
  unfold x y at c f
  unfold x at he
  linarith only [c,f,he]

end Test
end MIPStar.GapFormal.HalfGap.Exterior
end

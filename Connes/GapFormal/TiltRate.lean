import Connes.GapFormal.TwoBudgets

/-! Dinur/paper/costweighted.tex eq:tilt. Keep the variance of the
projected center separate from the squared norm of its mean. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset

section
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι}

section

namespace Family
variable (L : Family p ι) (C : ι → ℂ)

/-- Mean residual after projecting the proposed center. -/
def A := p.mean L.U-L.M *ᵥ C
/-- Mean component of the center outside the local ranges. -/
def O := C-L.M *ᵥ C

/-- Split exterior energy into the mean exterior term and projection variance. -/
lemma split_variance : N₂ (L.O C)+var p (L.applied C) = ip C (L.O C) := by
  rw [L.var_applied,O,sq_sub,ip_sub_r,ip_self]
  ring

/-- Decompose spread into two variances and two squared means. -/
theorem four_parts :
    var p (L.residual C)+N₂ (L.A C)+N₂ (L.O C)+var p (L.applied C) = p.spread L.U C := by
  rw [add_assoc _ (N₂ (L.O C)),L.split_variance,var,L.mean_residual,A,sub_add_cancel]
  exact L.spread_eq C

end Family

/-- Allow a rational downward rounding of δ = coefficient σ. -/
structure Shift (t s σ : ℝ) : Prop where
  slope : 1 < t
  positive : 0 < s
  less : s < 1
  shift : 0 < σ
  variance : coefficient σ+s/2 ≤ t*s
  means : t*(coefficient σ)^2 ≤ s*(t*s-coefficient σ)

namespace Shift
variable (h : Shift t s σ)
include h

/-- The shift coefficient never exceeds one. -/
lemma small : coefficient σ ≤ 1 := by
  unfold coefficient
  rw [← div_eq_inv_mul]
  exact (div_le_one (by have := h.shift; positivity)).mpr (by linarith)

/-- Split the shift cross term between the two squared norms. -/
lemma charge (a b : ι → ℂ) :
    2*t*coefficient σ*ip a b ≤
      t*s*N₂ a+(t*s-coefficient σ)*N₂ b := by
  have ht := zero_lt_one.trans h.slope
  have e := sq_nonnegative (s • a - coefficient σ • b)
  rw [sq_sub,sq_scale,sq_scale,ip_smul_l,ip_smul_r] at e
  apply le_of_mul_le_mul_left _ h.positive
  linarith only [mul_nonneg ht.le e,mul_le_mul_of_nonneg_right h.means (sq_nonnegative b)]

variable [DecidableEq ι]

/-- Charge the mean change in the cross term and discard a nonpositive quadratic term from the
commuting complement projections. -/
theorem shift_cross (op : Opposite L R) (C : ι → ℂ) :
    2*t*ip (L.A C) (R.A C) ≤
      2*t*ip (p.mean L.U-smooth σ L.M *ᵥ C) (q.mean R.U-smooth σ R.M *ᵥ C)+
      t*s*(N₂ (L.A C)+N₂ (R.A C))+
      (t*s-coefficient σ)*(N₂ (L.O C)+N₂ (R.O C)) := by
  have he := mul_nonneg (mul_nonneg (zero_lt_one.trans h.slope).le
    (sq_nonneg (coefficient σ))) (op.means_out C)
  have h₁ := h.charge (L.A C) (R.O C)
  have h₂ := h.charge (R.A C) (L.O C)
  rw [ip_sym (R.A C)] at h₂
  simp only [smooth_action _ h.shift.le,Family.O,Family.A,ip_add_l,ip_add_r,
    ip_sub_l,ip_sub_r,ip_smul_l,ip_smul_r] at h₁ h₂ he ⊢
  linarith only [h₁,h₂,he]

end Shift

end

/-! The four contributions
share one coefficient ts in the sum of cross and exterior errors. -/
section
variable [DecidableEq ι]

namespace Shift

variable (h : Shift t s σ) (op : Opposite L R)

include h op

/-- Compare the paired smoothed projections using both exterior quadratic forms. -/
lemma product (C : ι → ℂ) :
    ip (smooth σ L.M *ᵥ C) (smooth σ R.M *ᵥ C) ≤
      ip (L.M *ᵥ C) (R.M *ᵥ C) + coefficient σ*(ip C (L.O C)+ip C (R.O C)) := by
  have hc := (coeff_bounds h.shift.le).1
  have he : 0 ≤ 2*coefficient σ - coefficient σ^2 := by
    linarith only [hc,pow_two (coefficient σ),mul_le_of_le_one_right hc h.small]
  have hp := mul_nonneg he (op.means_out C)
  simp only [Family.O,smooth_action _ h.shift.le,ip_add_l,ip_add_r,ip_smul_l,ip_smul_r,
    ip_sub_l,ip_sub_r,ip_sym (L.M *ᵥ C) C] at hp ⊢
  linarith only [hp]

/-- Charge the correlated interior pairing to the smoothed means and the total spread. -/
theorem interior (w : Coupled p q μ s) (C : ι → ℂ) :
    2*t*μ.E (fun z => ip (L.residual C z.1) (R.residual C z.2)) +
      μ.E (fun z => N₂ C - ip (L.applied C z.1) (R.applied C z.2)) ≤
    2*t*ip (p.mean L.U-smooth σ L.M *ᵥ C) (q.mean R.U-smooth σ R.M *ᵥ C) +
      (N₂ C - ip (smooth σ L.M *ᵥ C) (smooth σ R.M *ᵥ C)) +
      t*s*spread L R C := by
  have h₁ := w.ip_upper (L.residual C) (R.residual C)
  rw [L.mean_residual,R.mean_residual] at h₁
  have h₂ := w.ip_lower (L.applied C) (R.applied C)
  rw [L.mean_applied,R.mean_applied] at h₂
  have h₃ := h.shift_cross op C
  have h₄ := h.product op C
  rw [← L.split_variance,← R.split_variance] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h.variance
    (add_nonneg (var_nn p (L.applied C)) (var_nn q (R.applied C)))
  rw [μ.sub,μ.const,spread,← L.four_parts,← R.four_parts]
  unfold Family.A at h₃ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (zero_lt_one.trans h.slope).le,h₂,h₃,h₄,h₅]

end Shift
end

/-! Taking the covariance
after combining the two terms improves the exterior price. -/
namespace Family

variable (L : Family p ι) (a : ι → ℂ)

/-- Twice the supported vector minus the projection of the comparison vector. -/
def reflected (x : X) := (2:ℝ) • L.U x-L.applied a x

/-- Average the reflected family before applying the covariance bound. -/
lemma mean_reflected :
    p.mean (L.reflected a) = (2:ℝ) • p.mean L.U-L.M *ᵥ a := by
  unfold reflected
  rw [mean_diff,L.mean_applied]
  simp only [Draw.mean,Finset.smul_sum,smul_comm (2:ℝ)]

/-- Variance of 2U-Pa at a shifted inverse. -/
theorem reflected_variance (hs : 0 ≤ σ)
    (ha : L.M *ᵥ a + σ • a = p.mean L.U) :
    var p (L.reflected a) ≤ 4*var p L.U := by
  have e : p.E (fun x => N₂ (L.reflected a x)) =
      4*p.E (fun x => N₂ (L.U x)) + ip a (L.M *ᵥ a) - 4*ip (p.mean L.U) a := by
    have h (x) : ip (L.U x) (L.applied a x) = ip (L.U x) a :=
      (L.orth x).reduce _ _ (L.fixed x)
    simp only [reflected,sq_sub,sq_scale,ip_smul_l,h,p.sub,p.add,p.scale,L.energy,p.ip_mean]
    ring
  have h := var_nn p (L.applied a)
  rw [L.var_applied] at h
  rw [var,e,mean_reflected,sq_sub,sq_scale,ip_smul_l,var]
  have ht : ip (p.mean L.U) a - ip (p.mean L.U) (L.M *ᵥ a) =
      ip a (L.M *ᵥ a)-N₂ (L.M *ᵥ a) + σ*ip a (a-L.M *ᵥ a) := by
    rw [← ha,ip_add_l,ip_add_l,ip_sym (L.M *ᵥ a) a,ip_self,ip_smul_l,
      ip_smul_l,ip_sub_r]
    ring
  linarith only [ht,h,mul_nonneg hs (L.outside_nn a)]

end Family

/-! Dinur/paper/costweighted.tex eq:tilt, the improved exterior square.
The shift σ and correlation s can now differ. -/

/-- Split the reflected error between the two quadratic charges. -/
private lemma reflect_cost {u v x y A B : ℝ} (hs : 0 < s) (hr : 0 < σ)
    (h₁ : x ≤ 4*u) (h₂ : y ≤ v)
    (h : 2*|A-B| ≤ s*(s/(2*σ)*x+(s/(2*σ))⁻¹*y)) :
    B ≤ A+s^2/σ*u+σ*v := by
  have he : s*(s/(2*σ)*x+(s/(2*σ))⁻¹*y) ≤
      s*(s/(2*σ)*(4*u)+(s/(2*σ))⁻¹*v) :=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))) hs.le
  have ht : s*(s/(2*σ)*(4*u)+(s/(2*σ))⁻¹*v) = 2*(s^2/σ*u+σ*v) := by
    field_simp
    ring
  linarith only [h.trans (he.trans_eq ht),neg_le_abs (A-B)]

/-- Use reflection to bound exterior leakage with a variance penalty scaled by squared
correlation. -/
lemma Opposite.reflect (h : Opposite L R) (w : Coupled p q μ s) (hs : 0 < s)
    (hr : 0 < σ) (a : ι → ℂ) (ha : L.M *ᵥ a + σ • a = p.mean L.U) :
    ip (p.mean L.U) (a-R.M *ᵥ a) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) + s^2/σ*var p L.U := by
  have e : μ.E (fun z => ip (L.reflected a z.1) (R.outside a z.2)) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) := by
    apply μ.mono
    intro z
    rw [Family.reflected,ip_sub_l,ip_smul_l]
    exact h.lower ..
  have g := w.corr (L.reflected a) (R.outside a) (by positivity : 0 < s/(2*σ))
  have hv : var q (R.outside a) ≤ ip a (a-R.M *ᵥ a) := by
    rw [R.var_outside]
    exact R.var_applied_le a
  have b := reflect_cost hs hr (L.reflected_variance a hr.le ha) hv g
  rw [L.mean_reflected,R.mean_outside,ip_sub_l,ip_smul_l] at b
  have he : ip (p.mean L.U) (a-R.M *ᵥ a) =
      ip (L.M *ᵥ a) (a-R.M *ᵥ a)+σ*ip a (a-R.M *ᵥ a) := by
    rw [← ha,ip_add_l,ip_smul_l]
  linarith only [b,he,e]

/-- The regularizer absorbs the variance charge of the opposite side. -/
theorem Opposite.tilt_leakage [DecidableEq ι] (h : Opposite L R)
    (w : Coupled p q μ s) (hs : 0 < s) (hr : 0 < σ) (a : ι → ℂ)
    (ha : smooth σ L.M *ᵥ a = p.mean L.U) :
    ip (p.mean L.U) (a-smooth σ R.M *ᵥ a) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) + s^2/σ*var p L.U := by
  rw [smooth_gap _ hr.le]
  rw [resolve] at ha
  exact h.reflect w hs hr _ ha

/-! Dinur/paper/costweighted.tex eq:tilt, with the midpoint
displacement of costmoving.tex eq:displace retained explicitly. -/
variable [DecidableEq ι] {Z : X → Y → ι → ℂ} {a b C : ι → ℂ}

/-- Combined motion multiplier with the displacement and regularization errors. -/
def tiltedH (t k c s σ : ℝ) :=
  k+2*(t*s*(1+c)+k*(s^2/σ))/(1-s)

namespace Shift
variable (h : Shift t s σ) (op : Opposite L R) (w : Coupled p q μ s)
    (hz : ∀ x y, joint L R x y *ᵥ Z x y = Z x y)
include h op w hz

/-- Pay the exterior correction using the leakage and the correlation-dependent variance term. -/
lemma exterior (ha : smooth σ L.M *ᵥ a = p.mean L.U)
    (hb : smooth σ R.M *ᵥ b = q.mean R.U) :
    ip (p.mean L.U) (a-smooth σ R.M *ᵥ a)+ip (q.mean R.U) (b-smooth σ L.M *ᵥ b) ≤
      d L R μ Z - dIn L R μ Z + s^2/σ*total L R := by
  have hl := op.tilt_leakage w h.positive h.shift a ha
  have hr := op.symm.tilt_leakage w.swap h.positive h.shift b hb
  rw [Draw.map_E] at hr
  have e := μ.cong fun z => op.exterior_eq (hz z.1 z.2)
  rw [μ.sub,μ.add] at e
  unfold d dIn
  simp only [Prod.fst_swap,Prod.snd_swap] at hr
  linarith only [hl,hr,e,mul_le_mul_of_nonneg_left (var_bound L R)
    (div_nonneg (sq_nonneg s) h.shift.le)]

/-- Local price with a common shift in the two compressed actions. -/
theorem motion (hk : 0 ≤ k) (hc : 0 ≤ c)
    (ha : smooth σ L.M *ᵥ a = p.mean L.U) (hb : smooth σ R.M *ᵥ b = q.mean R.U)
    (he : Feasible (smooth σ L.M) (smooth σ R.M) t k c (p.mean L.U) (q.mean R.U) a b C) :
    bill L R μ Z t C ≤ tiltedH t k c s σ*d L R μ Z+(t-k)*dIn L R μ Z ∧
      N₂ (C-center L R) ≤ c*(total L R/2) := by
  have ht := (zero_lt_one.trans h.slope).le
  have h₀ := μ.mono fun z => op.pointwise (hz z.1 z.2) C ht
  rw [μ.add,μ.add,μ.scale,μ.scale] at h₀
  have h₁ := mul_le_mul_of_nonneg_left (h.exterior op w hz ha hb) hk
  have h₂ := h.interior op w C
  have h₃ := (displacement L R hc h.shift.le ha hb he).1
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg ht h.positive.le)
  have h₅ : (t*s*(1+c)+k*(s^2/σ))*total L R ≤
      2*(t*s*(1+c)+k*(s^2/σ))/(1-s)*d L R μ Z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h.less)]
    have hs := h.positive
    have hu := h.shift
    unfold d
    linarith only [mul_le_mul_of_nonneg_left (covered L R w hs.le Z)
      (show 0 ≤ t*s*(1+c)+k*(s^2/σ) by positivity)]
  constructor
  · unfold bill tiltedH dIn
    unfold dIn at h₁
    linarith only [h₀,h₁,h₂,h₄,h₅,he.1]
  · rw [spread_eq] at h₃
    linarith only [h₃]

end Shift

end

/-! Dinur/paper/costweighted.tex eq:tilt to costdirect.tex.
Keep displacement relative to the actual midpoint. -/
open scoped ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000

variable {J : Type} {price : J → Penalty} {T s σ t k c : ℝ}

/-- Shifted price for one conditional law. -/
structure Sharp (price : J → Penalty) (t k c s σ T : ℝ) : Prop where
  shift : Shift t s σ
  nonneg : 0 ≤ k
  disp : 0 ≤ c
  scalar : Scalar t k c
  cost : Funds price (tiltedH t k c s σ) (t-k) T

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}

/-- Apply the improved motion rate to the full and projected displacement charges. -/
lemma Sharp.payment (h : Sharp price t k c s σ T) (p : Draw X) (q : Draw Y) (μ : Draw (X × Y)) :
    let L := left S p
    let R := right S q
    tiltedH t k c s σ*d L R μ S.z+(t-k)*dIn L R μ S.z ≤ T*E₂ μ S.D := by
  simp only [d,dIn,E₂,← μ.scale,← μ.add]
  apply μ.mono
  intro z
  rw [inside,product_eq]
  exact h.cost.use (S.cost z.1 z.2) (add_nonneg (sq_nonnegative _) (sq_nonnegative _))

/-- Cost of the real comparison on a mixed center and its movement. -/
theorem Sharp.apply (h : Sharp price t k c s σ T) (w : Coupled p q μ s) :
    ∃ C, E₂ μ (rejectAt S C) ≤ (1+1/(t-1))*E₂ μ (Signal.loss S)+T*E₂ μ S.D ∧
      N₂ (C-p.center q S.u S.v) ≤ c*p.variation q S.u S.v (p.center q S.u S.v) := by
  obtain ⟨a,b,C,ha,hb,hV⟩ := local_feasible (p:=p) (q:=q) S h.shift.shift h.scalar
  have f (x y) : joint (left S p) (right S q) x y *ᵥ S.z x y = S.z x y := by
    rw [product_eq]
    exact S.fix_z ..
  have he := h.shift.motion (opposite S p q) w f h.nonneg h.disp ha hb hV
  refine ⟨C,?_,he.2⟩
  have e := μ.mono fun z => loss_change S z.1 z.2 h.shift.slope C
  rw [μ.add,μ.scale] at e
  have h' := he.1.trans (h.payment S p q μ)
  simp only [bill,product_eq] at h'
  exact e.trans (add_le_add_right h' _)

/-- At zero displacement the center is specified uniquely. -/
theorem Sharp.fixed (h : Sharp price t k 0 s σ T) (w : Coupled p q μ s) :
    E₂ μ (rejectAt S (p.center q S.u S.v)) ≤
      (1+1/(t-1))*E₂ μ (Signal.loss S)+T*E₂ μ S.D := by
  obtain ⟨C,hC,he⟩ := h.apply S w
  rw [zero_mul] at he
  have hc : C = p.center q S.u S.v := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
    ((dot_sq _).trans (by rw [le_antisymm he (sq_nonnegative _)]; simp)))
  rwa [hc] at hC

end MIPStar.GapFormal.Moving

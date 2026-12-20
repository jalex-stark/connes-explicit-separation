import Connes.GapFormal.Prices

/-! Dinur/paper/costweighted.tex eq:tilt. Keep the variance of the
projected center separate from the squared norm of its mean. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι}

namespace Family
variable (L : Family p ι) (C : ι → ℂ)

/-- Mean residual after projecting the proposed center (eq:tilt). -/
def A := p.mean L.U-L.M *ᵥ C
/-- Mean component of the center outside the local ranges (eq:tilt). -/
def O := C-L.M *ᵥ C

/-- Split exterior energy into the mean exterior term and projection variance (eq:tilt). -/
lemma split_variance : N₂ (L.O C)+var p (L.applied C) = ip C (L.O C) := by
  rw [L.var_applied,O,sq_sub,ip_sub_r,ip_self]
  ring

/-- Decompose spread into two variances and two squared means (eq:tilt). -/
theorem four_parts :
    var p (L.residual C)+N₂ (L.A C)+N₂ (L.O C)+var p (L.applied C) = p.spread L.U C := by
  rw [add_assoc _ (N₂ (L.O C)),L.split_variance,var,L.mean_residual,A,sub_add_cancel]
  exact L.spread_eq C

end Family

/-- Allow a rational downward rounding of δ = coefficient σ (eq:tilt). -/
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

/-- The shift coefficient never exceeds one (eq:tilt). -/
lemma small : coefficient σ ≤ 1 := by
  unfold coefficient
  rw [← div_eq_inv_mul]
  exact (div_le_one (by have := h.shift; positivity)).mpr (by linarith)

/-- Split the shift cross term between the two squared norms (eq:tilt). -/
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
commuting complement projections (eq:tilt). -/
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

#print axioms Family.four_parts
#print axioms Shift.charge
#print axioms Shift.shift_cross
end MIPStar.GapFormal.Moving

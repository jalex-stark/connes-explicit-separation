import Connes.GapFormal.TiltSplit

/-! Dinur/paper/costweighted.tex eq:tilt. The four contributions
share one coefficient ts in the sum of cross and exterior errors. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι}

variable [DecidableEq ι]
namespace Shift
variable (h : Shift t s σ) (op : Opposite L R)
include h op

/-- Compare the paired smoothed projections using both exterior quadratic forms (eq:tilt). -/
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

/-- Charge the correlated interior pairing to the smoothed means and the total spread (eq:tilt). -/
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

#print axioms Shift.product
#print axioms Shift.interior
end MIPStar.GapFormal.Moving

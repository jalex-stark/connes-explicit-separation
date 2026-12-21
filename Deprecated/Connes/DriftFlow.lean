import Connes.DriftFlow

/-! Declarations formerly in `Connes.DriftFlow` that no main theorem uses. -/

/-! The finite stationary-flow argument of NORMALIZATION.md, §6.
Indices may include both central block labels and the independent signs. -/
namespace MIPStar.ConnesDrift

open Finset Real
noncomputable section

variable {E : Type*} [Fintype E]

/-- Weighted zero mean bounds the second moment by the squared error of
any competing scalar, so the matrix proof need not choose a median. -/
theorem centred (m v : E → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hv : ∑ i, m i * v i = 0) (a : ℝ) :
    ∑ i, m i * v i ^ 2 ≤ ∑ i, m i * (v i - a)^2 := by
  have h (i : E) :
      m i * v i^2 - (2*a) * (m i*v i) ≤ m i * (v i-a)^2 := by
    linarith [mul_nonneg (hm i) (sq_nonneg a)]
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, ← mul_sum, hv, mul_zero, sub_zero] at ht
  exact ht

namespace Flow

variable (f : Flow E)

end Flow

#print axioms centred

end
end MIPStar.ConnesDrift

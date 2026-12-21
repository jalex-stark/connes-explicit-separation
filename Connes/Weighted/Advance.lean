import Connes.Weighted.Itinerary
import Connes.Weighted.Propagate
import Connes.Weighted.Weight
import Connes.Weighted.Phase

/-! The recutting recurrence for a variable strong target m. If i
is the current exponent, one phase attains every j with
2j ≤ i + m + 10. -/
namespace MIPStar.Connes.Weighted

open AltPort Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n i j m p k l : ℕ} {a : ℝ} {B : Base d} {P Q : CMatrix d}

theorem advance_cost (a : ℝ) (hj : 2*j ≤ i+m+10) :
    32 * ((3/4)*budget (m+25) a) * ((4096/3)*budget i a) ≤ (budget j a)^2 := by
  rw [show 32 * ((3/4)*budget (m+25) a) * ((4096/3)*budget i a) =
       2^15 * (budget (m+25) a * budget i a) by ring,
    budget_mul,budget_sq,← pow_two]
  exact budget_shift (sq_nonneg _) (by omega)

end MIPStar.Connes.Weighted

import Connes.GapFormal.Charge

/-! Dinur/paper/costterminal.tex, eq:checkprice. The elementary norm
calculations for combining the two root bounds. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Allocation
open Real
set_option maxHeartbeats 900000

variable {x y a b c d k u v : ℝ}

/-- Cauchy for two independently scaled inputs, including zero inputs (eq:checkprice). -/
lemma scaled_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : x^2 ≤ a*c) (g : y^2 ≤ b*d) :
    (x+y)^2 ≤ (a+b)*(c+d) := by
  have s : 2*x*y ≤ b*c+a*d := by
    apply le_of_sq_le_sq _ (by positivity)
    have e := mul_le_mul h g (sq_nonneg y) (mul_nonneg ha hc)
    linarith only [e,sq_nonneg (b*c-a*d)]
  linarith only [h,g,s]

/-- Bound the square of a scaled root at a positive allocation (eq:checkprice). -/
lemma scale_root (k : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    (k*√c)^2 ≤ k^2/a*(a*c) := by
  rw [mul_pow,sq_sqrt hc,← mul_assoc,div_mul_cancel₀ _ ha.ne']
end MIPStar.GapFormal.Signal.Allocation

import Connes.Dinur.BridgeClosed.Scalar

/-! Declarations formerly in `Connes.Dinur.BridgeClosed.Scalar` that no main theorem uses. -/

/-!
Scalar end of the closed trial. The normalized cube estimate is required
only at positive mass. The score statement also handles zero mass.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeClosed

variable {P v β e c d l s : ℝ}

/-- Uniform coefficient version, allowing slack in the combined price. -/
theorem score_of_price {C : ℝ} (hs : s ≤ P) (hp : 0 ≤ P) (hq : P ≤ 1) (hv : v < 1)
    (h : 0 < P → Real.sqrt ((1-v)*P) ≤ price e c β * Real.sqrt (1-P))
    (hC : price e c β ≤ C) :
    s ≤ C^2 / (1-v + C^2) :=
  score_bound hs hp hq hv fun hp' =>
    (h hp').trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

#print axioms score_of_price
end MIPStar.Connes.Dinur.BridgeClosed

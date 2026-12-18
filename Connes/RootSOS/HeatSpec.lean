module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
/-! FINITE2 §2. Parameters for the finite powers of ALT's lazy operator. -/
namespace MIPStar.Connes.RootSOS

noncomputable section

/-- Residual accuracy for an individual tuple before combining two maps. -/
def heatError (β : ℝ) : ℝ := (β / 2^20)^2

/-- Logarithmic iteration length. With the smallest allowed gap this makes
the pure exponential error at most β⁸. -/
def heatSteps (β : ℝ) : ℕ := ⌈4096 * Real.log (β⁻¹)⌉₊

end
end MIPStar.Connes.RootSOS

import Connes.AltStatement

/-! ALT, arXiv:2609.37761v2, pre:lazy-markov and pre:energy.
The real trace pairing is used throughout. -/
namespace MIPStar.ConnesALT

open Microstate Matrix ConnesRound Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d h : ℕ}

/-- The two inverse conjugations, paired as in pre:lazy-markov. -/
def symmStep (u : unitary (M d)) (x : M d) :=
  u.val * x * u.valᴴ + u.valᴴ * x * u.val

/-- ALT pre:lazy-markov, in one coordinate. -/
def markov (u : Fin h → unitary (M d)) (x : M d) :=
  (1/2 : ℝ) • x + (4 * h : ℝ)⁻¹ • ∑ j, symmStep (u j) x

end
end MIPStar.ConnesALT

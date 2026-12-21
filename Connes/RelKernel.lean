import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.IntervalCases

/-! A kernel checker for products of conjugates of the literal relators from Circuit.lean.
No table produced outside Lean is trusted by this implication. -/
namespace MIPStar.ConnesRel

variable {G : Type*} [Group G] {l : ℕ → G} {j a b : G} {u v w : List ℕ}

/-- Group commutator convention used throughout the paper. -/
def cm (a b : G) : G := a*b*a⁻¹*b⁻¹

end MIPStar.ConnesRel

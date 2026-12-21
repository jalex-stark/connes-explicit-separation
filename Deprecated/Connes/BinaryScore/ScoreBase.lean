import Deprecated.Connes.BinaryScore.InterfaceBase

/-! Scoring the binary event queries and the original predicates. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

noncomputable section
variable (G : Game X Y A B) (e : Bool ≃ B)

def reject (V : A → B → Bool) (p : A → B → ℝ) :=
  ∑ i, ∑ b, if V i b then 0 else p i b

def cost (p : Corr X Y A B) := ∑ x, ∑ y, G.w x y * reject (G.V x y) (p x y)

end

end MIPStar.Connes.BinaryScore

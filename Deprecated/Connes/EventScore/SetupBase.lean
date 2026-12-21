import Deprecated.Connes.BinaryScore.ScoreBase

/-! Single-event, double-event and marginal tests for an arbitrary finite answer set. -/
namespace MIPStar.Connes.EventScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

abbrev Left (X A : Type) := Option (X × A)
abbrev Right (X Y A : Type) := Y ⊕ Left X A
abbrev Transcript (X Y A B : Type) := Corr (Left X A) (Right X Y A) Bool B

noncomputable section

variable (G : Game X Y A B) (e : Bool ≃ B)

variable (p : Transcript X Y A B)

end

end MIPStar.Connes.EventScore

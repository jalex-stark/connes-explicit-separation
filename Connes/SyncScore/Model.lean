import Connes.EventScore.Setup

/-! A synchronous model of the source game. Events may come from different latent questions. -/
namespace MIPStar.Connes.SyncScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open EventScore (Left Right)

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

variable (G : Game X Y A B) (e : Bool ≃ B)

def event (x : X) (i : A) : Right X Y A := .inr (some (x,i))

def Model : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (S : CoStrategy (Right X Y A) (Right X Y A) Bool Bool H),
    (∀ z a b, a ≠ b → S.corr z z a b = 0) ∧
    (∀ x y i b, G.w x y ≠ 0 → G.V x y i b = false →
      S.corr (event x i) (.inl y) true (e.symm b) = 0) ∧
    (∀ x i j, i ≠ j → S.corr (event x i) (event x j) true true = 0) ∧
    ∀ x, ∑ i, S.corr (event x i) (event x i) true true = 1

#print axioms Model
end MIPStar.Connes.SyncScore

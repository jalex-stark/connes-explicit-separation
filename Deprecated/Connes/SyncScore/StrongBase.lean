import Deprecated.Connes.SyncScore.Model

/-! Relabel the latent binary event strategy while preserving all excluded cells. -/
namespace MIPStar.Connes.SyncScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open EventScore (Left Right)

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

variable (G : Game X Y A B) (e : Bool ≃ B)

def Strong : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (S : CoStrategy (Right X Y A) (Right X Y A) Bool Bool H),
    (∀ z a b, a ≠ b → S.corr z z a b = 0) ∧
    (∀ x y i b, G.V x y i b = false →
      S.corr (event x i) (.inl y) true (e.symm b) = 0) ∧
    (∀ x i j, i ≠ j → S.corr (event x i) (event x j) true true = 0) ∧
    ∀ x, ∑ i, S.corr (event x i) (event x i) true true = 1

variable {G e}

variable {U V C : Type} [Fintype U] [Fintype V] [Fintype C] [DecidableEq C]

end MIPStar.Connes.SyncScore

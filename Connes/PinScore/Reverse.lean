import Connes.PinScore.Board

/-! Swapping both players keeps the class of commuting and finite strategies. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace

variable {l w : ℕ}

def reverse (p : Sheet l w) : Sheet l w := fun x y a b => p y x b a

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def swapCo (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H) :
    CoStrategy (Slot l w) (Slot l w) Bit Bit H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice := S.bob
  bob := S.alice
  alice_pos := S.bob_pos
  bob_pos := S.alice_pos
  alice_sum := S.bob_sum
  bob_sum := S.alice_sum
  comm _ _ _ _ := (S.comm _ _ _ _).symm

theorem swapCo_corr (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H) :
    (swapCo S).corr = reverse S.corr := by
  funext x y a b
  exact congrArg (fun T : H →L[ℂ] H => (inner ℂ S.ψ (T S.ψ)).re) (S.comm y x b a).symm

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable (Q : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ)

#print axioms swapCo_corr
end MIPStar.Connes.PinScore

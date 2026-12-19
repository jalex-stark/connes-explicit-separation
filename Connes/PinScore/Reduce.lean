import Connes.PinScore.Setup
import Connes.PinScore.Reverse
import Connes.SyncScore.Model
import Connes.SyncScore.Copies

/-! One binary question per row and one per existing sign. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open EventScore (Right corr_dot corr_l corr_r)
open BinaryScore (bits dprod dprod_swap)
open SyncScore (event Model agree symmetry)

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Right (Fin l) (Fin w) J) (Right (Fin l) (Fin w) J) Bool Bool H)
    (hs : ∀ z a b, a ≠ b → S.corr z z a b = 0)

def root : Slot l w → Right (Fin l) (Fin w) J
  | .inl y => .inl y
  | .inr i => event i 0

def read : Slot l w → (Bit ≃ Bool)
  | .inl _ => (bits rfl).symm
  | .inr _ => (bits rfl).symm.trans (Equiv.swap true false)

theorem read_zero (i : Fin l) : read (w := w) (.inr i) 0 = true := rfl

noncomputable def reduce : CoStrategy (Slot l w) (Slot l w) Bit Bit H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x a := S.alice (root x) (read x a)
  bob y b := S.bob (root y) (read y b)
  alice_pos _ _ := S.alice_pos _ _
  bob_pos _ _ := S.bob_pos _ _
  alice_sum x := ((read x).sum_comp _).trans (S.alice_sum _)
  bob_sum y := ((read y).sum_comp _).trans (S.bob_sum _)
  comm _ _ _ _ := S.comm _ _ _ _

include hs

theorem synchronized (x : Slot l w) (a b : Bit) (h : a ≠ b) :
    (reduce S).corr x x a b = 0 :=
  hs _ _ _ (fun k => h ((read x).injective k))

theorem reversed : reverse (reduce S).corr = (reduce S).corr := by
  funext x y a b
  exact symmetry _ (synchronized S hs) y x b a

#print axioms read_zero
#print axioms reduce
#print axioms synchronized
#print axioms reversed
end MIPStar.Connes.PinScore

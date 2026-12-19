import Connes.PinSide.Used
import Connes.Amplify.Table
import Connes.Amplify.Labels

/-! The code uses every sign for Alice and every sign and row for Bob. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore
open Amplify

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)

def compile : CGame :=
  table (fun i j => weight s e (.inl i) (slots.symm j))
    (fun i j => check s (.inl i) (slots.symm j))

theorem sizes : let R := compile s e;
    R.nX = w ∧ R.nY = w+l ∧ R.nA = 2 ∧ R.nB = 2 ∧ R.weights.length = w*(w+l) :=
  ⟨rfl,rfl,rfl,rfl,table_size _ _⟩

noncomputable def trimmed := RowsOnly.trim (board s e) (.inl : Fin w → Slot l w)

theorem table_weight_eq (x : Fin w) (y : Slot l w) :
    (compile s e).toGame.w x (slots y) = (trimmed s e).w x y := by
  change ((compile s e).weight x (slots y) : ℝ) = _
  rw [compile,table_weight]
  simp only [Equiv.symm_apply_apply,trimmed,RowsOnly.trim,board]

theorem accept (x : Fin w) (y : Slot l w) (a b : Bit) :
    (compile s e).toGame.V x (slots y) a b = check s (.inl x) y a b := by
  unfold compile
  rw [table_accept]
  simp only [Equiv.symm_apply_apply]

theorem table_total : (compile s e).toGame.total = (trimmed s e).total := by
  symm
  exact Finset.sum_congr rfl fun x _ =>
    Fintype.sum_equiv slots _ _ fun y => (table_weight_eq s e x y).symm

noncomputable def transport : Labels (trimmed s e) (compile s e).toGame where
  x := Equiv.refl _
  y := slots
  a := Equiv.refl _
  b := Equiv.refl _
  law x y := congrArg₂ (fun a b : ℝ => a/b) (table_weight_eq s e x y) (table_total s e)
  accept := accept s e

#print axioms sizes
#print axioms transport
end MIPStar.Connes.PinSide

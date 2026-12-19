import Connes.PinBalance.Split
import Connes.Amplify.Table
import Connes.Amplify.Labels

/-! A rectangular table with all signs and the designated rows on each side. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore
open PinSide
open Amplify

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)

variable {k m : ℕ} (σ : (Fin k ⊕ Fin m) ≃ Fin l)

def compile : CGame :=
  table (fun i j => times s e (side σ) (inclL σ (slots.symm i)) (inclR σ (slots.symm j)))
    (fun i j => lookup s (inclL σ (slots.symm i)) (inclR σ (slots.symm j)))

theorem sizes : let R := compile s e σ;
    R.nX = w+k ∧ R.nY = w+m ∧ R.nA = 2 ∧ R.nB = 2 ∧
      R.weights.length = (w+k)*(w+m) :=
  ⟨rfl,rfl,rfl,rfl,table_size _ _⟩

noncomputable def trimmed := trim (verifier s e (side σ)) (inclL σ) (inclR σ)

theorem table_weight_eq (x : Slot k w) (y : Slot m w) :
    (compile s e σ).toGame.w (slots x) (slots y) = (trimmed s e σ).w x y := by
  change ((compile s e σ).weight (slots x) (slots y) : ℝ) = _
  rw [compile,table_weight]
  simp only [Equiv.symm_apply_apply,trimmed,trim,verifier]

theorem accept (x : Slot k w) (y : Slot m w) (a b : Bit) :
    (compile s e σ).toGame.V (slots x) (slots y) a b =
      lookup s (inclL σ x) (inclR σ y) a b := by
  unfold compile
  rw [table_accept]
  simp only [Equiv.symm_apply_apply]

theorem table_total : (compile s e σ).toGame.total = (trimmed s e σ).total := by
  symm
  refine Fintype.sum_equiv slots _ _ fun x => ?_
  exact Fintype.sum_equiv slots _ _ fun y => (table_weight_eq s e σ x y).symm

noncomputable def transport : Labels (trimmed s e σ) (compile s e σ).toGame where
  x := slots
  y := slots
  a := Equiv.refl _
  b := Equiv.refl _
  law x y := congrArg₂ (fun a b : ℝ => a/b) (table_weight_eq s e σ x y) (table_total s e σ)
  accept := accept s e σ

#print axioms sizes
#print axioms transport
end MIPStar.Connes.PinBalance

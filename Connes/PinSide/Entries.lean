import Connes.PinSide.Board

/-! Each orientation of a signed pair and each remaining checked answer. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)
open PinScore

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)
variable (p : Sheet l w)

noncomputable def costAt (z : Slot l w × Slot l w) : ℝ :=
  reject (check s z.1 z.2) (p z.1 z.2)

theorem direct (hs : Ready s) :
    ((touched s).map (fun z => costAt s p (edge z))).sum =
      ((labels s).map (hit p)).sum :=
  cells s p hs

theorem backward (hs : Ready s) :
    ((touched s).map (fun z => costAt s p (edge z).swap)).sum =
      ((labels s).map (hit (reverse p))).sum := by
  rw [← cells s _ hs]
  congr 1
  apply List.map_congr_left
  intro z _
  change reject (test s (edge z).2 (edge z).1) (p _ _) = _
  unfold debit reject
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [test_swap]; rfl

theorem diagonal (x : Fin w) (a : Bit) :
    costAt s p (.inl x,.inl x) = disagrees p (.inl x) a :=
  same s p (.inl x) a

theorem standard (i : Fin l) (x : Fin w) (hx : claimed s i x) (a : Bit)
    (h : sign s i x = a) :
    costAt s p (.inl x,row i) = p (.inl x) (row i) (opp a) 0 := by
  have q : check s (.inl x) (row i) = test s (.inl x) (row i) := by
    funext b c
    simp [check,row,hx]
  change reject (check s (.inl x) (row i)) _ = _
  rw [q]
  exact (key s p i x a h).1

theorem solo (he : Free s e) (i : Fin l) :
    costAt s p (.inl (e i),row i) =
      p (.inl (e i)) (row i) 0 1 + p (.inl (e i)) (row i) 1 1 := by
  simp [costAt,reject,check,row,he i,Bit,Fin.sum_univ_two]

#print axioms direct
#print axioms backward
#print axioms diagonal
#print axioms standard
#print axioms solo
end MIPStar.Connes.PinSide

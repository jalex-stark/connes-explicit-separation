import Connes.PinScore.Board
import Connes.PinScore.Count

/-! A merged question pair charges each distinct signed label exactly once. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (p : Sheet l w)

noncomputable def debit (z : Slot l w × Slot l w) : ℝ :=
  reject (test s z.1 z.2) (p z.1 z.2)

noncomputable def hit (x : Label w) : ℝ :=
  p (yes x.1) (yes x.2) x.1.2 x.2.2

theorem touch {z : Label w} (hz : z ∈ labels s) : coords z ∈ touched s :=
  List.mem_dedup.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)

variable (hs : Ready s)
include hs

theorem cell (x y : Fin w) :
    (if (x,y) ∈ touched s then debit s p (edge (x,y)) else 0) =
      ∑ a : Bit, ∑ b : Bit, if ((x,a),(y,b)) ∈ labels s then
        hit p ((x,a),(y,b)) else 0 := by
  split
  next h =>
    obtain ⟨hne,hrev⟩ := hs.forward _ h
    change x ≠ y at hne
    unfold debit reject
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    have hr : ((y,b),(x,a)) ∉ labels s := fun k => hrev (touch s k)
    simp [edge,test,hne,hr,hit,yes]
  next h =>
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp [show ((x,a),(y,b)) ∉ labels s from fun k => h (touch s k)]

theorem cells :
    ((touched s).map (fun z => debit s p (edge z))).sum =
      ((labels s).map (hit p)).sum := by
  have hd : (touched s).Nodup := List.nodup_dedup _
  rw [← once _ hd, ← once _ hs.unique]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => cell s p hs x y

#print axioms cell
#print axioms cells
end MIPStar.Connes.PinScore

import Connes.GapFormal.SingleDegree

/-! Dinur/paper/costtranscript.tex. The suffix of the grid at
any stage. Peel off one grid index without a multiplicity factor. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Eighteen indices into the fifteen chosen field elements (sec:sums). -/
abbrev Grid := Fin 18 → Fin 15
/-- Coordinates of the summation grid not yet fixed at a given stage (sec:sums). -/
abbrev Rest (j : Fin 19) := {i : Fin 18 // j.val ≤ i.val} → Fin 15

/-- Identify the initial suffix with the entire grid (sec:sums). -/
def firstGrid : Grid ≃ Rest 0 where
  toFun v i := v i
  invFun w i := w ⟨i,Nat.zero_le _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Prepend a chosen index to the remaining suffix (sec:sums). -/
def combine (j : Fin 18) (a : Fin 15) (v : Rest j.succ) : Rest j.castSucc :=
  fun i => if h : j.val+1 ≤ i.val.val then v ⟨i.val,h⟩ else a

/-- Separate the next grid coordinate bijectively from the later ones (sec:sums). -/
def peel (j : Fin 18) : (Fin 15 × Rest j.succ) ≃ Rest j.castSucc where
  toFun v := combine j v.1 v.2
  invFun v := (v ⟨j,le_rfl⟩,fun i => v ⟨i.val,le_trans (Nat.le_succ _) i.property⟩)
  left_inv v := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact dif_neg (Nat.not_succ_le_self _)
    · exact dif_pos i.property
  right_inv v := by
    funext i
    change combine j _ _ i = _
    unfold combine
    split
    · rfl
    · have m : i.val = j := Fin.ext (by have := i.property; simp at this; omega)
      exact congrArg v (Subtype.ext m.symm)

variable (E : Fin 15 ↪ F)
/-- Realize a grid index as a field point (sec:sums). -/
def grid (u : Grid) : Point F := fun i => E (u i)

/-- Use challenges before the stage and grid entries at all remaining coordinates (sec:sums). -/
def fill (j : Fin 19) (z : Point F) (w : Rest j) : Point F :=
  fun i => if h : j.val ≤ i.val then E (w ⟨i,h⟩) else z i

/-- Partial sum after the specified number of challenges (sec:sums). -/
def claims (f : Point F → F) (z : Point F) (j : Fin 19) := ∑ v : Rest j, f (fill E j z v)

/-- The initial claim sums over the entire grid (sec:sums). -/
lemma initial (f : Point F → F) (z : Point F) : claims E f z 0 = ∑ u, f (grid E u) := by
  rw [claims,← firstGrid.sum_comp]
  refine sum_congr rfl fun i _ => congrArg f ?_
  funext j
  simp [fill,firstGrid,grid]

/-- The last claim evaluates the function on the challenge point (sec:sums). -/
lemma terminal (f : Point F → F) (z : Point F) :
    claims E f z (Fin.last 18) = f z := by
  letI : IsEmpty {i : Fin 18 // (Fin.last 18).val ≤ i.val} :=
    ⟨fun i => (Nat.not_le.mpr i.val.isLt) i.property⟩
  rw [claims,Fintype.sum_unique]
  apply congrArg f
  funext i
  exact dif_neg (Nat.not_le.mpr i.isLt)

#print axioms peel
#print axioms initial
#print axioms terminal
end MIPStar.GapFormal.ScalePrice.SumTest

import Connes.GapFormal.GridLayers

/-! Dinur/paper/costdirections.tex, shifted Hankel minors. Rows
and columns are zero based, with entry index r + l(j) - j. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Adjacent
namespace Block
variable {n : ℕ} (l : Fin n ↪o Fin 18)

/-- Neighboring values cannot both occur in the index list (sec:directions). -/
def Separated := ∀ i j, (l i).val+1 ≠ (l j).val

/-- The increasing enumeration of a sparse set is separated (sec:directions). -/
theorem of_sparse {S : Finset (Fin 18)} (h : Sparse S) :
    Separated (S.orderEmbOfFin rfl) := fun i j =>
  h _ (S.orderEmbOfFin_mem _ i) _ (S.orderEmbOfFin_mem _ j)

/-- The j-th selected index is at least j (sec:directions). -/
lemma base (j : Fin n) : j.val ≤ (l j).val := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have e := l.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega

/-- Column offset obtained by subtracting the column position from its selected index
(sec:directions). -/
def shift (j : Fin n) := (l j).val-j.val

/-- Nonadjacency makes the column offsets strictly increasing (sec:directions). -/
lemma increasing (h : Separated l) : StrictMono (shift l) := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have a := base l i.castSucc
    have e := l.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have k := h i.castSucc i.succ
    unfold shift
    simp only [Fin.val_succ,Fin.val_castSucc] at *
    omega

/-- On the diagonal the shifted index is the original selected coordinate (sec:directions). -/
lemma diag (i : Fin n) : i.val + shift l i = (l i).val :=
  Nat.add_sub_of_le (base l i)

variable (h : Separated l)
include h
/-- Every shifted row and column index lies below eighteen (sec:directions). -/
lemma index_lt (i j : Fin n) : i.val+shift l j < 18 := by
  rcases le_total i j with t|t
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Fin.le_def.mp t) _)
      ((diag l j).trans_lt (l j).isLt)
  · exact lt_of_le_of_lt (Nat.add_le_add_left ((increasing l h).monotone t) _)
      ((diag l i).trans_lt (l i).isLt)

/-- Point coordinate used at one entry of the shifted Hankel matrix (sec:directions). -/
def index (i j : Fin n) : Fin 18 := ⟨_,index_lt l h i j⟩

/-- The diagonal index is the selected coordinate (sec:directions). -/
lemma diagonal (i : Fin n) : index l h i i = l i := Fin.ext (diag l i)

/-- Shifted Hankel submatrix of the point coordinates (sec:directions). -/
def minor (x : Point F) : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => x (index l h i j)

end Block
#print axioms Block.increasing
#print axioms Block.index_lt
#print axioms Block.diagonal
end MIPStar.GapFormal.ScalePrice.Codes

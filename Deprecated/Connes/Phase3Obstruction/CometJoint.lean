import Connes.Phase3Obstruction.CometJoint
import Deprecated.Connes.Phase3Obstruction.CometMoves

/-! Declarations formerly in `Connes.Phase3Obstruction.CometJoint` that no main theorem uses. -/

/-!
Keep the four shifts together. Only one exceptional term can
occur on any fixed power, so the three squared exceptional
displacements can be paid separately in the total.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset
open Variance (Bridges Motion)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {X Z : CMatrix d} {δ q : ℝ} {u : UnitaryMatrix d} {j : Fin 5}

theorem rest (h : Shift B δ q X u j) (hx : matrixOpNorm X ≤ 1) (i : Fin 5) (n : F) :
    disp (ad u (B.H i ^ n.val)) X ≤
      term B X u j i n + disp (B.H i ^ n.val) X + 180*δ := by
  have p := (h.rest (j+1) (by fin_cases j <;> decide)).pos
  by_cases w : i = j
  · subst i
    rw [term,if_pos rfl,exceptional]
    linarith only [p,disp_pos (B.H j ^ n.val) X]
  rw [term,if_neg w,zero_add,ad_pow]
  linarith only [((h.rest i w).pow n.val).disp hx,mul_le_mul_of_nonneg_right
    (Residue.val_bound n) (show 0 ≤ δ by linarith only [p])]

theorem entry (g : Moves B δ) (t : Shift B δ q X B.t 3) (u : Shift B δ q X B.u 4)
    (v : Shift B δ q X B.v 2) (hx : matrixOpNorm X ≤ 1) (i : Fin 5) (n : F) :
    16*disp (B.H i ^ n.val) (joint B X)^2 ≤
      6/5*((term B X B.t 3 i n)^2 + (term B X B.u 4 i n)^2 + (term B X B.v 2 i n)^2) +
      30*(3*disp (B.H i ^ n.val) X^2 + disp (B.H (turn i) ^ n.val) X^2 + (612*δ)^2) := by
  have e : (term B X B.t 3 i n + term B X B.u 4 i n + term B X B.v 2 i n)^2 =
      (term B X B.t 3 i n)^2 + (term B X B.u 4 i n)^2 + (term B X B.v 2 i n)^2 := by
    fin_cases i <;> simp +decide [term]
  have a : disp (ad B.r (B.H i ^ n.val)) X ≤ disp (B.H (turn i) ^ n.val) X + 72*δ := by
    rw [ad_pow]
    linarith only [((g.permutes i).pow n.val).disp hx,
      mul_le_mul_of_nonneg_right (Residue.val_bound n) g.cycle.pos]
  rw [←e]
  apply price (disp_pos _ _)
  linarith only [a,translate B X (B.H i ^ n.val),rest t hx i n,rest u hx i n,rest v hx i n]

#print axioms entry
end
end MIPStar.Connes.Phase3Obstruction.Comet

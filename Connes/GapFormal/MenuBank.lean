import Connes.GapFormal.MenuColumns
import Connes.GapFormal.MenuComparison

/-! sec:packed. Integer-weighted fee on the actual prompt tests. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tableau
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open Passage
open Incidence (Pairing Design Label)
open Panel (Face word)

variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι × κ → ℂ) (M : AKey → Projectors A ι) (N : BKey → Projectors B κ)

/-- Restrict the prompt measurements to the square rows and columns (sec:packed). -/
def board : Board Label A B ι κ where
  row1 := M .one
  row2 := M .two
  row3 i := M (.three i)
  col1 := N .one
  col2 := N .two
  col3 := N (.three ())

/-- Actual event cost at an ordered pair of roles (sec:packed). -/
def fee (x : AKey) (y : BKey) := event v (M x) (N y) (bad T S G P x y)

/-- Weighted panel loss for the extracted measurements (sec:packed). -/
def due := Panel.mass T S (board M N) v (M .ask) (N .ask) (N .mirror) (M .mirror)
  (fun i => N (.ref i)) (fun i => M (.ref i)) G P

/-- An unused prompt pair costs zero (sec:packed). -/
lemma unused (m : Projectors A ι) (n : Projectors B κ) :
    event v m n (fun _ _ => false) = 0 := by simp [event]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the first row (sec:packed). -/
lemma column0 : columns (fee T S G P v M N) .one =
    32*event v (M .one) (N .one) (Panel.test11 T S) +
    49*event v (M .one) (N .two) (Tile.disagree T.spin T.seed) +
    48*event v (M .one) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed) +
    66*event v (M .one) (N .ask) (fun a b => Panel.testD S b a) := by
  change 32*event v (M .one) (N .one) (Panel.test11 T S) +
    49*event v (M .one) (N .two) (Tile.disagree T.spin T.seed) +
    48*event v (M .one) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed) +
    66*event v (M .one) (N .ask) (fun a b => Panel.testD S b a) +
    28*event v (M .one) (N .mirror) (fun _ _ => false) +
    11*(∑ j : Fin 3, event v (M .one) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the second row (sec:packed). -/
lemma column1 : columns (fee T S G P v M N) .two =
    32*event v (M .two) (N .one) (Tile.disagree S.seed S.spin) +
    48*event v (M .two) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin) +
    11*(∑ i, event v (M .two) (N (.ref i)) (Panel.testX T i)) := by
  change 32*event v (M .two) (N .one) (Tile.disagree S.seed S.spin) +
    49*event v (M .two) (N .two) (fun _ _ => false) +
    48*event v (M .two) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin) +
    66*event v (M .two) (N .ask) (fun _ _ => false) +
    28*event v (M .two) (N .mirror) (fun _ _ => false) +
    11*(∑ i, event v (M .two) (N (.ref i)) (Panel.testX T i)) = _
  simp only [unused,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for a labeled third row (sec:packed). -/
lemma column2 (i : Label) : columns (fee T S G P v M N) (.three i) =
    32*event v (M (.three i)) (N .one) (Tile.disagree S.seed (Tile.col G P (word S T) i)) +
    49*event v (M (.three i)) (N .two) (Tile.disagree T.spin (Tile.col G P (word S T) i)) +
    48*event v (M (.three i)) (N (.three ()))
      (Tile.disagree (fun a => Tile.fuse (word T S a)) (Tile.last G P (word S T) i)) := by
  change 32*event v (M (.three i)) (N .one) (Tile.disagree S.seed (Tile.col G P (word S T) i)) +
    49*event v (M (.three i)) (N .two) (Tile.disagree T.spin (Tile.col G P (word S T) i)) +
    48*event v (M (.three i)) (N (.three ()))
      (Tile.disagree (fun a => Tile.fuse (word T S a)) (Tile.last G P (word S T) i)) +
    66*event v (M (.three i)) (N .ask) (fun _ _ => false) +
    28*event v (M (.three i)) (N .mirror) (fun _ _ => false) +
    11*(∑ j : Fin 3, event v (M (.three i)) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the joint question (sec:packed). -/
lemma column3 : columns (fee T S G P v M N) .ask =
    32*event v (M .ask) (N .one) (Panel.testD T) +
    28*event v (M .ask) (N .mirror) (Panel.testM T) +
    11*(∑ i, event v (M .ask) (N (.ref i)) (Panel.testJ T i)) := by
  change 32*event v (M .ask) (N .one) (Panel.testD T) +
    49*event v (M .ask) (N .two) (fun _ _ => false) +
    48*event v (M .ask) (N (.three ())) (fun _ _ => false) +
    66*event v (M .ask) (N .ask) (fun _ _ => false) +
    28*event v (M .ask) (N .mirror) (Panel.testM T) +
    11*(∑ i, event v (M .ask) (N (.ref i)) (Panel.testJ T i)) = _
  simp only [unused,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the mirror question (sec:packed). -/
lemma column4 : columns (fee T S G P v M N) .mirror =
    66*event v (M .mirror) (N .ask) (fun a b => Panel.testM S b a) := by
  change 32*event v (M .mirror) (N .one) (fun _ _ => false) +
    49*event v (M .mirror) (N .two) (fun _ _ => false) +
    48*event v (M .mirror) (N (.three ())) (fun _ _ => false) +
    66*event v (M .mirror) (N .ask) (fun a b => Panel.testM S b a) +
    28*event v (M .mirror) (N .mirror) (fun _ _ => false) +
    11*(∑ j : Fin 3, event v (M .mirror) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero,zero_add]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for a reference question (sec:packed). -/
lemma column5 (i : Fin 3) : columns (fee T S G P v M N) (.ref i) =
    49*event v (M (.ref i)) (N .two) (fun a b => Panel.testX S i b a) +
    66*event v (M (.ref i)) (N .ask) (fun a b => Panel.testJ S i b a) := by
  change 32*event v (M (.ref i)) (N .one) (fun _ _ => false) +
    49*event v (M (.ref i)) (N .two) (fun a b => Panel.testX S i b a) +
    48*event v (M (.ref i)) (N (.three ())) (fun _ _ => false) +
    66*event v (M (.ref i)) (N .ask) (fun a b => Panel.testJ S i b a) +
    28*event v (M (.ref i)) (N .mirror) (fun _ _ => false) +
    11*(∑ j : Fin 3, event v (M (.ref i)) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero,zero_add]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- The weighted role sum equals four copies of the panel mass (sec:packed). -/
lemma collect :
    ordered (fee T S G P v M N) = 4*due T S G P v M N := by
  rw [pay_rows]
  simp only [column0,column1,column2,column3,column4,column5,
    Draw.add,Draw.scale,sum_add_distrib,← mul_sum]
  simp only [due,Panel.mass,Panel.squareMass,Panel.amountA,Panel.amountB,Panel.score,
    Panel.localA,Panel.localB,Panel.Charges.due,Panel.normal,Panel.inverse,
    Tile.e12,Tile.e13,Tile.e21,Tile.e23,Tile.e31,Tile.e32,Tile.e33,board,word]
  ring

#print axioms collect
end MIPStar.GapFormal.ScalePrice.Tableau

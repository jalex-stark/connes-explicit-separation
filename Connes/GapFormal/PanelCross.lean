import Connes.GapFormal.PanelSides

/-! sec:packed. The merged 11 test and the two old sides. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Panel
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

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
    (Zed : Board Label A B ι κ) (v : ι × κ → ℂ)
    (J : Projectors A ι) (L : Projectors B κ)
    (M : Projectors B κ) (N : Projectors A ι)
    (R : Fin 3 → Projectors B κ) (H : Fin 3 → Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)

/-- Read the seed and spin components of an answer (sec:packed). -/
def word (a : A) := (S.seed a,T.spin a)
/-- Test both summaries and both seeds in cell eleven (sec:packed). -/
def test11 := Passage.disagree T.toTags S.toTags T.report S.report

/-- Cost of the merged comparison in the first cell (sec:packed). -/
def score := event v Zed.row1 Zed.col1 (test11 T S)
/-- Recovery charges for the first player (sec:packed). -/
def localA := normal T J Zed.row2 Zed.col1 M R v
/-- Recovery charges for the opposite player (sec:packed). -/
def localB := inverse S L Zed.col2 Zed.row1 N H v
/-- Averaged comparison after recovering both old measurements (sec:packed). -/
def old := averaged T.toTags S.toTags T.report S.report
  (pvm lft Zed.row1) v (pvm lft J) (pvm rgt L)
  (pvm lft (group Zed.row2 T.spin)) (pvm rgt (group Zed.col2 S.spin))

/-- Pay for the recovered comparison from the merged and two local prices (sec:packed). -/
lemma cross :
    √(old T S Zed v J L) ≤ 2*√(score T S Zed v) +
    (localA T Zed v J M R).total + (localB S Zed v L N H).total := by
  have a := Actor.apart (ι:=ι) (κ:=κ)
  have b := Actor.opp _ _ a
  let X := group Zed.row2 T.spin
  let Y := group Zed.col2 S.spin
  have w := averaged_le T.toTags S.toTags T.report S.report v
    (split_sides _ _ Zed.row1 Zed.col1 a) (split_sides _ _ J Zed.col1 a)
    (split_sides _ _ X Zed.col1 a) (split_sides _ _ L Zed.row1 b)
    (split_sides _ _ Y Zed.row1 b) (split_sides _ _ J L a)
    (split_sides _ _ J Y a) (split_sides _ _ X L a) (split_sides _ _ X Y a)
  have p := bound _ _ T J Zed.row2 Zed.col1 M R v a
  have q := bound _ _ S L Zed.col2 Zed.row1 N H v b
  rw [normal_eq] at p
  rw [inverse_eq] at q
  rw [Passage.merged,played] at w
  exact w.trans (add_le_add (add_le_add le_rfl p) q)

#print axioms cross
end MIPStar.GapFormal.ScalePrice.Panel

import Connes.GapFormal.PanelCross

/-! sec:packed. The recovered branch movement is precisely the square Fourier cost. -/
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
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V) (d : Fiber P.twist T.ask T.scheme)
    (e : Fiber P.twist S.ask S.scheme) {δ : ℝ}

/-- Fourier price of moving the two projected arrays (sec:packed). -/
def blade := Tile.budget G P (word T S) (word S T) Zed v

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq I] [DecidableEq O] [DecidableEq C] in
/-- Identify the data vector with the first seed array (sec:packed). -/
lemma to_first :
    dataVector S.toTags (pvm lft Zed.row1) v = Tile.basisL (word T S) Zed v := by
  funext j
  change (group (pvm lft Zed.row1) S.seed).E j *ᵥ v = _
  rw [lift_group]
  rfl

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq I] [DecidableEq O] [DecidableEq C] [Fintype F] in
/-- Identify the translated seed projection with the Fourier branch (sec:packed). -/
lemma to_branch :
    shiftedBranch T.toTags (group Zed.row2 T.spin) (group Zed.col2 S.spin)
      P.twist v Zed.col1 = fun r s => Tile.branch (word T S) (word S T) Zed v P s r := by
  funext r s
  simp only [shiftedBranch,shiftedVector,move,obs_group]
  rfl

include d e in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Use the Fourier cost and recovered comparison to pay for the old gap (sec:packed). -/
lemma price (h : Prior T.ask S.ask T.report S.report δ) :
    √(δ*N₂ v) ≤ blade T S Zed v G P + √(old T S Zed v J L) := by
  have a := Passage.price_le T.toTags S.toTags T.report S.report J L
    (group Zed.row2 T.spin) (group Zed.col2 S.spin) P.twist d e v Zed.col1 Zed.row1 h
  rw [to_first T S Zed v,to_branch T S Zed v P] at a
  exact a.trans (add_le_add (Tile.fourier (word T S) (word S T) Zed v P G) le_rfl)

include d e in
/-- Bound the old root gap entirely by the physical comparison charges (sec:packed). -/
theorem complete_price (h : Prior T.ask S.ask T.report S.report δ) :
    √(δ*N₂ v) ≤ blade T S Zed v G P + (2*√(score T S Zed v) +
    (localA T Zed v J M R).total + (localB S Zed v L N H).total) :=
  (price T S Zed v J L G P d e h).trans
    (add_le_add le_rfl (cross T S Zed v J L M N R H))

#print axioms complete_price
end MIPStar.GapFormal.ScalePrice.Panel

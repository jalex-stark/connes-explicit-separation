import Connes.GapFormal.PassChange

/-! costshift.tex. Identifying the result on the first seed projection. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 320000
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

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (J : Projectors A ι) (L : Projectors B κ) (X : Projectors V ι) (Y : Projectors V κ)
    (p : Twist V) (d : Fiber p T.ask T.scheme) (e : Fiber p S.ask S.scheme)
    (v : ι × κ → ℂ)
variable (D : Projectors B κ) {δ : ℝ}
local notation "K₀" => V × V × V
variable (P : Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Identify the lifted seed comparison with the original bipartite event (sec:freegame). -/
lemma unlift (w : ι × κ → ℂ) (s k l : V) :
    risk (shift T f (pvm lft J) (pvm lft X) k s)
      (shift S g (pvm rgt L) (pvm rgt Y) l s) w mismatch =
    result T S f g J L X Y w s k l := by
  simp only [shift,recovered,restore,lift_reflect,lift_group,played,result]

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Collapse the repeated array onto the first party's seed projections (sec:freegame). -/
lemma collapse :
    run T S f g J L X Y (fun _ => dataVector S (pvm lft P) v) =
    averaged T S f g (pvm lft P) v (pvm lft J) (pvm rgt L) (pvm lft X) (pvm rgt Y) := by
  rw [unroll,averaged]
  refine Draw.cong _ fun k => Draw.cong _ fun l => ?_
  simp only [joined,unlift]

include d e in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Bound the old root gap by the movement price and the recovered comparison (sec:freegame). -/
theorem price_le (h : Prior T.ask S.ask f g δ) :
    √(δ*N₂ v) ≤ √(fare (shiftedBranch T X Y p v D) (dataVector S (pvm lft P) v)) +
      √(averaged T S f g (pvm lft P) v (pvm lft J) (pvm rgt L) (pvm lft X) (pvm rgt Y)) := by
  rw [add_comm,← collapse]
  exact (sqrt_le_sqrt (branch_lower T S f g J L X Y p d e v D h)).trans
    (change T S f g J L X Y _ _)

#print axioms collapse
#print axioms price_le
end MIPStar.GapFormal.ScalePrice.Passage

import Connes.GapFormal.SlotRates

/-! costfirst.tex. Ordered pair of comparisons with fixed aliases. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

open Connes.Dinur Connes.Dinur.Bridge
open BridgeJoin (event event_nn event_le reject sq_nonnegative)
local notation "N₂" => BridgeJoin.sq
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)
variable (u : ι × κ → ℂ) (M : Raw F ι) (N : Raw F κ)

variable (i : Side) (g : Fixed F) (z : Situ F) (m n : Mode) (x y : Bearing F)
local notation "any" => (fun _ => true)

/-- Summary of a local answer for one ordering of the two modes (sec:intermediate). -/
def sideRead (b : Bearing F) :=
  summary r e c i z.1 z.2.1 z.2.2 b.2 m n

/-- Disagreement of the two visible summary readings (sec:intermediate). -/
def fee :=
  err u (M (display d g.1 g.2.1 z m x)) (N (display d g.1 g.2.2 z n y))
    any any (sideRead r e c i z m n x) (sideRead r e c (!i) z n m y)

/-- Average the ordered disagreement over independent line data (sec:intermediate). -/
def test := (Dirs).E fun x => (Dirs).E fun y => fee r e c d u M N i g z m n x y

/-- Exchange the two local tapes leaving the common flags fixed (sec:intermediate). -/
def turn (g : Fixed F) : Fixed F := (g.1,g.2.2,g.2.1)

/-- Identify ideal loss at the reconstructed seed with the ordered comparison (sec:intermediate). -/
lemma fee_at :
    idealLoss r e c d u M N (build d g z (m,x) (n,y)) = fee r e c d u M N false g z m n x y := by
  unfold idealLoss risk fee
  congr 1
  all_goals
    simp only [build,idealTest,compareAt,chosen,arrange,Equiv.coe_fn_mk,
      common,bit_cast,play_cast,sideRead]
  rfl

/-- Exchanging the players and local choices reverses the ordered test (sec:intermediate). -/
lemma test_back :
    test r e c d (Decoder.reverse u) N M (!i) (turn g) z n m = test r e c d u M N i g z m n := by
  rw [test,test,Draw.flip]
  refine Draw.cong _ fun x => Draw.cong _ fun y => ?_
  simp only [fee,turn,Bool.not_not,Arc.rev]

/-- The pilot mixture covers all six ordered comparisons on fixed private data
(sec:intermediate). -/
lemma paid_modes :
    six (test r e c d u M N false g z) ≤
    (picks F).E (fun a => (picks F).E fun b => idealLoss r e c d u M N (build d g z a b)) := by
  simp only [picks,Draw.product_E,fee_at]
  refine (retain _ (fun _ _ => Draw.nn _ fun _ => Draw.nn _ fun _ => err_nn ..)).trans_eq ?_
  exact Draw.cong _ fun _ => Draw.flip ..

#print axioms fee_at
#print axioms test_back
#print axioms paid_modes
end MIPStar.GapFormal.ScalePrice.First.Slot

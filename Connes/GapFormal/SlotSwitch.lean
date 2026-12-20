import Connes.GapFormal.SlotBridge

/-! costfirst.tex. Opposite physical orientation, including both full types. -/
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

open BridgeHybrid
variable (t o : Bool) (p : First.Pair F) (w : First.Weight F)
local notation "A₀" => (staff d i (Prod.fst g) (Prod.fst (Prod.snd g)) M)
local notation "B₀" => (staff d (!i) (Prod.fst g) (Prod.snd (Prod.snd g)) N)

open Decoder (reverse)
local notation "L₀" => (staff d false (Prod.fst g) (Prod.fst (Prod.snd g)) M)
local notation "R₀" => (staff d true (Prod.fst g) (Prod.snd (Prod.snd g)) N)
local notation "ζ" => (trial r e c d u M N false g t o p w)

/-- Reverse the physical ordering of a trial by swapping tapes and players (sec:intermediate). -/
lemma trial_swap :
    trial r e c d (reverse u) N M true (turn g) t o p w n m = ζ m n :=
  Draw.cong _ fun _ => test_back r e c d u M N false g _ m n

/-- Full against line realizes alignment in the reversed order (sec:intermediate). -/
lemma FL :
    ζ .full .line = if t = o then anchor (reverse u) R₀ L₀ r e c p w t else 0 := by
  rw [← trial_swap,LF]
  rfl

/-- Full against prefix realizes the reversed opening test (sec:intermediate). -/
lemma FC :
    (U Step).E (fun j => ζ .full (.prior j)) =
    prefixCost (reverse u) R₀ L₀ r p w o := by
  simp only [← trial_swap r e c d u M N g]
  exact CF r e c d (reverse u) N M true (turn g) t o p w

/-- Resolve the two possible orderings of the initial transcript comparison (sec:intermediate). -/
lemma BB :
    ζ .full .full =
    if o then startCost u L₀ R₀ p w else startCost (reverse u) R₀ L₀ p w := by
  cases o
  · rw [← trial_swap,FF]
    rfl
  · rw [FF]
    rfl

#print axioms FL
#print axioms FC
#print axioms BB
end MIPStar.GapFormal.ScalePrice.First.Slot

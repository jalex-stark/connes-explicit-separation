import Connes.GapFormal.SlotSwitch

/-! costfirst.tex. Average the two independent type bits after exposing the two pilots. -/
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

/-- Expand the six selected modes for fixed type bits (sec:intermediate). -/
lemma both_types :
    six ζ = lineRate^2*lines u L₀ R₀ p t+
      lineRate*fullRate*((if t = !o then anchor u L₀ R₀ r e c p w t else 0)+
        (if t = o then anchor (reverse u) R₀ L₀ r e c p w t else 0))+
      fullRate^2*(if o then startCost u L₀ R₀ p w else startCost (reverse u) R₀ L₀ p w)+
      prefixRate*fullRate*(prefixCost u L₀ R₀ r p w (!o)+
        prefixCost (reverse u) R₀ L₀ r p w o) := by
  rw [six,LL,LF,FL,BB,CF,FC]
  rfl

/-- Write the expectation over one fair bit as a half sum (sec:intermediate). -/
lemma toss (f : Bool → ℝ) : (Coin).E f = (f false+f true)/2 := by
  simp only [Draw.E,Draw.uniform,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  ring

/-- Average the two independent bits to balance the physical orientations (sec:intermediate). -/
theorem balance :
    (Coin).E (fun t => (Coin).E fun o =>
      six (trial r e c d u M N false g t o p w)) =
    (ordered u L₀ R₀ r e c p w+ordered (reverse u) R₀ L₀ r e c p w)/2 := by
  simp only [toss,both_types,ordered,portion,wP,wA,wB,wC,lines,Arc.clash_rev,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
  ring

#print axioms both_types
#print axioms balance
end MIPStar.GapFormal.ScalePrice.First.Slot

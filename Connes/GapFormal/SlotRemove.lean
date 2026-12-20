import Connes.GapFormal.SlotGated

/-! costfirst.tex. Transfer the ideal one-slot gap to the actual game. -/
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

/-- The private direction is uniform (sec:intermediate). -/
lemma raw_E (f : V F → ℝ) :
    (U (Private F)).E (fun v => f (raw v)) = (Pts).E f := by
  rw [← Wire.uniform_equiv arrange (fun v => f (raw v)),Wire.uniform_prod]
  simp only [Wire.uniform_prod (X:=Spare F) (Y:=Bearing F),
    Wire.uniform_prod (X:=V F) (Y:=F),raw,arrange,Equiv.coe_fn_mk,Draw.const]

/-- The two directions extracted from the seed are independent and uniform (sec:intermediate). -/
lemma two_raw (f : V F → V F → ℝ) :
    (U (Seed F)).E (fun s => f (raw s.2.1) (raw s.2.2)) =
    (Pts).E (fun x => (Pts).E (f x)) := by
  rw [Wire.uniform_prod]
  dsimp only
  rw [Draw.const,Wire.uniform_prod]
  simp only [raw_E]
  exact raw_E (fun x => (Pts).E (f x))

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)
variable (u : ι × κ → ℂ) (M : Raw F ι) (N : Raw F κ)

/-- Deduct the rank exceptions to obtain the physical gap of one over 14500 (sec:intermediate). -/
theorem remove (q : Fintype.card F = 2^18)
    (h : 999/1000*N₂ u ≤ 14400*(U (Seed F)).E (idealLoss r e c d u M N)) :
    1/14500*N₂ u ≤ GapFormal.loss (game r e c d) M N u := by
  have a := (U (Seed F)).mono (gated r e c d u M N)
  rw [Draw.add,Draw.scale',two_raw (fun x y => Stage.tag (¬independent x y)),
    ← loss_eq] at a
  have b := mul_le_mul_of_nonneg_right (parallel_bound q) (sq_nonnegative u)
  unfold tiny thin at b
  linarith only [a,b,h,sq_nonnegative u]

#print axioms remove
end MIPStar.GapFormal.ScalePrice.First.Slot

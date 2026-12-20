import Connes.GapFormal.ArcApply

/-! costfirst.tex sec:intermediate. Ideal one-slot gap without decoder assumptions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- First gap before deleting the rank exceptions, for arbitrary local players
(sec:intermediate). -/
theorem ideal_gap (q : Fintype.card F = 2^18) :
    999/1000*N₂ u ≤ 14400*ideal u M N r e c := by
  obtain ⟨l⟩ := BridgePVM.dilation (Outcome F) ι ι
  obtain ⟨l'⟩ := BridgePVM.dilation (Outcome F) κ κ
  choose P Q k using fun d x => found l l' u (M.line d x) (N.line d x) q
  have h : Covers (Enlarge.vec l l' u) (M.grow l) (N.grow l') P Q := k
  have a := covered _ _ _ _ _ r e c h q
  rwa [Enlarge.len,ideal_grow] at a

#print axioms ideal_gap
end MIPStar.GapFormal.ScalePrice.First.Arc

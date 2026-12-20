import Connes.GapFormal.WiringRank

/-! costcircuit.tex. An eight-way table of rank flags. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

variable [Fintype F] [CharP F 2] (r : Root F)
variable {u v : X → V F}

/-- Record the two regularity flags and joint rank flag (sec:packing). -/
abbrev Ranks := Bool × Bool × Bool

/-- Evaluate the three flags on the two physical directions (sec:packing). -/
def ranks (u v : V F) : Ranks :=
  (decide (Slot.independent u v),decide (Slot.regular u),decide (Slot.regular v))

include r in
/-- Make arbitrary lookups of the three rank flags available (sec:packing). -/
theorem ranks_seen (q : Fintype.card F = 2^18) (h : View a u) (k : View a v) :
    Can a (488*4+23) (fun b => Lookup b (fun x => ranks (u x) (v x))) := by
  have g := (rank_seen r q h k).pair ((regular r q h).pair (regular r q k))
  refine g.seq (n:=12) ?_
  rintro b _ ⟨x,y,z⟩
  have d := y.pair r z
  rw [Fintype.card_bool] at d
  refine d.seq (n:=8) ?_
  intro c l w
  have t := (x.mono l).pair r w
  rw [Fintype.card_prod,Fintype.card_bool] at t
  exact t

#print axioms ranks_seen
end MIPStar.GapFormal.ScalePrice.Wiring

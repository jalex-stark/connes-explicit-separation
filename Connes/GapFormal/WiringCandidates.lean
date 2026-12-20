import Connes.GapFormal.WiringOutput

/-! costcircuit.tex. Combine all local candidate computations before routing. -/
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
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (d : Control F) (i : Side)
    {s : X → Slot.Seed F} {y : X → Answer F}

open Wide (readAt)
variable {p : X → F} {m n : X → Mode} {z : X → Geo F}

/-- Compute every candidate for the old comparison before selecting one (sec:packing). -/
lemma compute (k : Lookup a m) (l : Lookup a n) (h : (shared e).Has a z)
    (g : Seen a p) (u : View a y) :
    Can a (153 + 9809*4) (fun b => ∀ j, View b (fun x =>
      options r e c (z x) (p x) (m x) (n x) (y x) j)) := by
  have w := (shared_full e).get h
  have grid (i) : Stored a (fun x => (z x).2.2.1 i) := Input.stored h.snd.snd.fst i
  let line (x : X) := readAt (p x) (y x)
  have rel : Can a (459*4) (fun b => Seen b line) := horner r g u
  have z₁ := (full r u l).pair (supply_seen r u w.snd.snd.snd k w.snd.snd.fst)
  rw [show 153+9809*4 = 459*4+(459*4+290*4)+(153+8601*4) by decide]
  refine (rel.pair z₁).seq (n:=153+8601*4) ?_
  rintro b hb ⟨t,f,j⟩
  have v := packed_values r e c (p:=fun x => (z x).1)
    (z:=fun x => (z x).2.2.1) (fun i => (grid i).mono hb) (h.fst.mono hb)
    (w.snd.fst.mono hb) t
  refine v.map ?_
  intro b' l' out branch
  have raw := chain (u.mono (hb.trans l'))
  cases branch with
  | point => exact point (t.mono l')
  | payload i => exact point (out i)
  | last => exact point (raw.fst.atIndex (Fin.last 153)).seen
  | first => exact point (raw.fst.atIndex 0).seen
  | triple => exact f.mono l'
  | reply => exact j.mono l'

#print axioms compute
end MIPStar.GapFormal.ScalePrice.Wiring

import Connes.GapFormal.WiringControl

/-! costcircuit.tex. Reusable control bits from 596 further ANDs. -/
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
variable (d : Control F) {s : X → Slot.Seed F} (i : Side)

omit [Fintype F] [CharP F 2] in
/-- Existing control lookups survive enlargement (sec:packing). -/
lemma Active.mono (h : Active a d s) (l : a ≤ b) : Active b d s :=
  ⟨fun i => (h.1 i).mono l,h.2.mono l⟩

omit [Fintype F] [CharP F 2] in
/-- Read the combination of a pilot class and line flag (sec:packing). -/
lemma Active.line (h : Active a d s) :
    Lookup a (fun x => (kind (mode d i (s x)),tag d (s x))) :=
  (h.2.map (fun z => (own i z,z.1.2.1))).congr fun x =>
    Prod.ext (owns d i (s x)) rfl

include r in
omit [Fintype F] in
/-- Combine pilot, type and rank information using 596 binary products (sec:packing). -/
lemma controls (u : Lookup a (fun x => mode d false (s x)))
    (v : Lookup a (fun x => mode d true (s x))) (l : Lookup a (fun x => tag d (s x)))
    (m : Lookup a (fun x => axis d (s x)))
    (k : Lookup a (fun x => ranks (Slot.raw (s x).2.1) (Slot.raw (s x).2.2))) :
    Can a 596 (fun b => Active b d s) := by
  have modes := (u.map kind).pair r (v.map kind)
  have bits := l.pair r m
  rw [kinds] at modes
  rw [Fintype.card_bool] at bits
  refine (modes.pair bits).seq (n:=576) ?_
  rintro b hb ⟨w,y⟩
  have g := w.pair r y
  rw [Fintype.card_prod,Fintype.card_prod,kinds,Fintype.card_bool] at g
  refine g.seq (n:=512) ?_
  intro c hc t
  have z := t.pair r (k.mono (hb.trans hc))
  simp only [Fintype.card_prod,kinds,Fintype.card_bool] at z
  refine z.map fun _ hd p => ⟨?_,p⟩
  intro i
  cases i
  · exact u.mono (hb.trans (hc.trans hd))
  · exact v.mono (hb.trans (hc.trans hd))

#print axioms Active.line
#print axioms controls
end MIPStar.GapFormal.ScalePrice.Wiring

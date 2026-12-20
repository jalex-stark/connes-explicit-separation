import Connes.GapFormal.WiringObserve

/-! costpacked.tex. The whole rank and control computation on raw seed cells. -/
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
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (i : Side)
    {v : X → Vault F} {y : X → Answer F}

include r in
/-- Compute the complete control information from the padded seed layout (sec:packed). -/
lemma active (q : Fintype.card F = 2^18) (h : (vault e).Has a v) :
    Can a (4711+488*4) (fun b => Active b (switches e) (fun x => seed (v x))) := by
  let s (x : X) := seed (v x)
  have w : View a s := seed_view ((vault_full e).get h)
  have p := (Input.unpacked h.fst.fst).pilot r
  have t := (Input.unpacked h.fst.snd).pilot r
  have l := (Input.unpacked h.snd.fst.fst.fst).flag r
  have k := (Input.unpacked h.snd.fst.fst.snd).flag r
  have j := ranks_seen r q w.snd.fst.snd.fst.fst w.snd.snd.snd.fst.fst
  refine (((p.pair t).pair (l.pair k)).pair j).seq (n:=596) ?_
  rintro b _ ⟨⟨⟨f,g⟩,m,n⟩,o⟩
  exact controls r (switches e) (s:=s) f g m n o

#print axioms active
end MIPStar.GapFormal.ScalePrice.Wiring

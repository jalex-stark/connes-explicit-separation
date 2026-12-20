import Connes.GapFormal.ReferenceCut

/-! costpacked.tex. Binary control storage in the transmitted reference prompt. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Reference
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open Module (Dual)
open Wiring (Kind kind)

variable [Fintype F] [Algebra (ZMod 2) F] (e : Frame F)
variable [CharP F 2] (r : Root F) {q : X → Prompt F}

/-- Store the prompt with both controls in binary form (sec:packed). -/
def prompt : Input F (Prompt F) 934 :=
  (Input.bits e).prod (((Input.fields (Width.arr 153)).prod (Input.bits e)).prod
    (Input.fields (Width.geo.pair (Width.arr 24))))

omit [CharP F 2] in
/-- The reference prompt input exposes every field (sec:packed). -/
lemma full : (prompt e).Full :=
  (Input.full_bits e).prod
    (((Input.full_fields (Width.arr 153)).prod (Input.full_bits e)).prod
      (Input.full_fields (Width.geo.pair (Width.arr 24))))

/-- Count all modes including the 153 proper prefixes (sec:packed). -/
lemma modes : Fintype.card Mode = 156 := by decide

include r in
/-- Recover the joint mode and tag indicators within 2,358 cells (sec:packed). -/
lemma selectors (h : (prompt e).Has a q) :
    Can a 2358 (fun b => Lookup b
      (fun x => (Slot.mode (switches e) (q x),Slot.tag (switches e) (q x)))) := by
  have p := (Input.unpacked h.fst).pilot r
  have m := (Input.unpacked h.snd.fst.snd).flag r
  refine (p.pair m).seq (n:=312) ?_
  rintro b hb ⟨s,t⟩
  have k := s.pair r t
  rw [modes,Fintype.card_bool] at k
  exact k

#print axioms full
#print axioms modes
#print axioms selectors
end MIPStar.GapFormal.ScalePrice.Reference

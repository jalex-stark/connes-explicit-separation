import Connes.GapFormal.ReferenceRejoin

/-! costpacked.tex. A complete reference input including its pulled character. -/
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

open Incidence (Pairing)
variable (P : Pairing F (Board F)) {v : X → Board F}
variable {u : X → Query F} (i : Side) (j : Fin 3)

variable [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] (e : Frame F) (r : Root F)

/-- Input layout for a query paired with a board character (sec:packed). -/
def label : Input F (Query F × Board F) (Fintype.card J * 934 + 176947200) :=
  (Input.vec J (prompt e)).prod (Input.fields Width.board)

omit [CharP F 2] in
/-- This layout exposes every field of the reference label (sec:packed). -/
lemma label_full : (label e).Full :=
  (full e).vec.prod (Input.full_fields Width.board)

include r in
/-- One of the three block references, for a specified side of the old game (sec:packed). -/
theorem reference_input :
    ∃ l : Input F (Query F × Board F) (20120*65536), l.Full ∧
      View l.bank (fun x => P.pull ((plan (switches e) i).cut j x.1) x.2) := by
  have f : View (label e).bank id := label_full e
  have s := attach P i j e r (label e).has.fst f.snd
  obtain ⟨b,h,k,t,w⟩ := s.run (label e).legal
  have p : b.count ≤ 20120*65536 := by
    refine k.trans ((Nat.add_le_add_right (label e).count _).trans ?_)
    have nk : Fintype.card J = 65536 := Fintype.card_fin 65536
    rw [nk]
    decide
  exact ⟨⟨b,h,p⟩,f.mono t,w⟩

#print axioms label_full
#print axioms reference_input
end MIPStar.GapFormal.ScalePrice.Reference

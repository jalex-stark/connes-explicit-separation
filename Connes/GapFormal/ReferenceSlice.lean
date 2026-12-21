import Connes.GapFormal.ReferenceCut

/-! costpacked.tex. Binary control storage in the transmitted reference prompt (sec:packed). -/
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

section
variable [Fintype F] [Algebra (ZMod 2) F] (e : Frame F)
variable [CharP F 2] (r : Root F) {q : X → Prompt F}

/-- Store the prompt with both controls in binary form. -/
def prompt : Input F (Prompt F) 934 :=
  (Input.bits e).prod (((Input.fields (Width.arr 153)).prod (Input.bits e)).prod
    (Input.fields (Width.geo.pair (Width.arr 24))))

omit [CharP F 2] in
/-- The reference prompt input exposes every field. -/
lemma full : (prompt e).Full :=
  (Input.full_bits e).prod
    (((Input.full_fields (Width.arr 153)).prod (Input.full_bits e)).prod
      (Input.full_fields (Width.geo.pair (Width.arr 24))))

/-- Count all modes including the 153 proper prefixes. -/
lemma modes : Fintype.card Mode = 156 := by decide

include r in
/-- Recover the joint mode and tag indicators within 2,358 cells. -/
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

end

/-! costcircuit.tex. Restrict a full character to an arbitrary copy (sec:packing). -/
open Incidence (Pairing)

variable (P : Pairing F (Board F)) {v : X → Board F}

/-- Fix all but one component to zero in the input of the character. -/
def slice (v : X → Board F) (k : J) : X → Dual F (Vault F) :=
  fun x => (P.form (v x)).comp (LinearMap.single F (fun _ : J => Vault F) k)

/-- A visible board exposes the character on each individual copy. -/
lemma slice_known (h : View a v) (k : J) : Knows a (slice P v k) := by
  intro u
  let z := LinearMap.single F (fun _ : J => Vault F) k u
  exact (h (P.form z)).congr fun x => P.swap z (v x)

/-- Evaluate a pulled character using symmetry of the pairing. -/
lemma evaluate (L : Board F →ₗ[F] Board F) (l : Dual F (Board F)) (u : Board F) :
    l (P.pull L u) = P.form u (L (P.form.symm l)) := by
  have h := P.swap (P.form.symm l) (P.pull L u)
  simp only [Pairing.pull,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.dualMap_apply] at h
  exact h

/-- Sum the restricted characters to recover the original evaluation. -/
lemma rejoin (u : Board F) (x : X) :
    ∑ k, slice P v k x (u k) = P.form (v x) u := by
  simp only [slice,LinearMap.comp_apply,← map_sum]
  exact congrArg (P.form (v x)) (LinearMap.sum_single_apply (fun _ : J => Vault F) u)

end MIPStar.GapFormal.ScalePrice.Reference

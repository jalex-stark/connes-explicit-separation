import Connes.GapFormal.ReferencePrompt

/-! costcircuit.tex. Restrict a full character to an arbitrary copy. -/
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

/-- Fix all but one component to zero in the input of the character (sec:packing). -/
def slice (v : X → Board F) (k : J) : X → Dual F (Vault F) :=
  fun x => (P.form (v x)).comp (LinearMap.single F (fun _ : J => Vault F) k)

/-- A visible board exposes the character on each individual copy (sec:packing). -/
lemma slice_known (h : View a v) (k : J) : Knows a (slice P v k) := by
  intro u
  let z := LinearMap.single F (fun _ : J => Vault F) k u
  exact (h (P.form z)).congr fun x => P.swap z (v x)

/-- Evaluate a pulled character using symmetry of the pairing (sec:packing). -/
lemma evaluate (L : Board F →ₗ[F] Board F) (l : Dual F (Board F)) (u : Board F) :
    l (P.pull L u) = P.form u (L (P.form.symm l)) := by
  have h := P.swap (P.form.symm l) (P.pull L u)
  simp only [Pairing.pull,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.dualMap_apply] at h
  exact h

/-- Sum the restricted characters to recover the original evaluation (sec:packing). -/
lemma rejoin (u : Board F) (x : X) :
    ∑ k, slice P v k x (u k) = P.form (v x) u := by
  simp only [slice,LinearMap.comp_apply,← map_sum]
  exact congrArg (P.form (v x)) (LinearMap.sum_single_apply (fun _ : J => Vault F) u)

#print axioms slice_known
#print axioms evaluate
#print axioms rejoin
end MIPStar.GapFormal.ScalePrice.Reference

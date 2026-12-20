import Connes.GapFormal.RimUnique

/-! costincidence.tex. The basis and diagonal at each slot. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)

variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

/-- Membership in an active set is equivalent to inclusion in the assigned slots (sec:incidence). -/
lemma belongs_direction {t : Label} {j : Index} :
    j ∈ active C.slots t ↔ t ∈ C.slots j := by
  simp [active]

namespace Chart

/-- Recover the diagonal index of an incident label (sec:incidence). -/
def idx (C : Chart) (t : Label) (j : ↥(active C.slots t)) : Diag :=
  (C.order j).symm ⟨t,belongs_direction.mp j.property⟩

/-- View a diagonal position as an active index at its label (sec:incidence). -/
def point (C : Chart) (j : Index) (i : Diag) : ↥(active C.slots (C.slot j i)) :=
  ⟨j,C.belongs j i⟩

/-- The two incidence index maps undo one another (sec:incidence). -/
lemma idx_point (C : Chart) (j : Index) (i : Diag) :
    C.idx (C.slot j i) (C.point j i) = i := (C.order j).symm_apply_apply i

end Chart

namespace Vectors

/-- Index set active at a single label (sec:incidence). -/
abbrev Site (C : Chart) (t : Label) := ↥(active C.slots t)

/-- The active vectors at one label are linearly independent (sec:incidence). -/
lemma one (t : Label) : LinearIndependent F (fun j : Site C t => W.w j) := by
  have h := W.free t t
  rw [union_idempotent] at h
  exact h

/-- Complementary indices in an extension of the active family to a basis (sec:incidence). -/
abbrev Rest (t : Label) := ↥(Basis.sumExtendIndex (W.one t))

/-- Choose an adapted basis extending all active vectors (sec:incidence). -/
def basis (t : Label) : Basis (Site C t ⊕ W.Rest t) F V := Basis.sumExtend (W.one t)

/-- The adapted basis agrees with the sampled vectors on active indices (sec:incidence). -/
lemma basis_site (t : Label) (i : Site C t) : W.basis t (.inl i) = W.w i := by
  simp only [basis,Basis.sumExtend,Basis.reindex_apply,Equiv.symm_symm,
    Basis.extend_apply_self]
  rfl

/-- Assign an adapted plane to each label (sec:incidence). -/
def plane (t : Label) := Split.plane (W.basis t) (d ∘ C.idx t) P

/-- Membership in the active span gives an expansion using the sampled vectors (sec:incidence). -/
lemma expand (t : Label) {x : V} (h : Split.Inside (W.basis t) x) :
    expansion F W.w (active C.slots t) x := by
  obtain ⟨f,hf⟩ := h
  let a (j : Index) := if h : j ∈ active C.slots t then f ⟨j,h⟩ else 0
  refine ⟨a,?_⟩
  rw [← sum_coe_sort]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hf
  simp only [a,dif_pos i.property,basis_site]

end Vectors
#print axioms Chart.idx_point
#print axioms Vectors.basis_site
#print axioms Vectors.expand
end MIPStar.GapFormal.ScalePrice.Incidence

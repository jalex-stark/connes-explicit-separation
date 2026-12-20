import Connes.GapFormal.RimOutside

/-! costincidence.tex. Nontrivial expansions have a common second index. -/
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



variable {I : Type} [DecidableEq I] {w : I → V} {s t : Finset I} {x : V}

/-- Representation by a linear combination supported on a finite index set (sec:incidence). -/
def expansion (F : Type) [Field F] [Module F V] (w : I → V) (s : Finset I) (x : V) :=
  ∃ a : I → F, ∑ i ∈ s, a i • w i = x

/-- Express the restricted linear combination as a sum over the smaller set (sec:incidence). -/
private lemma restrict_sum (h : s ⊆ t) (a : I → F) :
    ∑ i : ↥t, (if i.val ∈ s then a i.val else 0) • w i =
    ∑ i ∈ s, a i • w i := by
  rw [sum_coe_sort t (fun i => (if i ∈ s then a i else 0) • w i)]
  simp only [ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

/-- A necessary nonzero coefficient forces the index into a second representation
(sec:incidence). -/
lemma forced (h : LinearIndependent F (fun i : ↥(s ∪ t) => w i))
    {a : I → F} (ha : ∑ i ∈ s, a i • w i = x)
    {k : I} (hk : k ∈ s) (nz : a k ≠ 0) (ht : expansion F w t x) : k ∈ t := by
  obtain ⟨b,hb⟩ := ht
  have p := (restrict_sum (w:=w) (subset_union_left (s₂:=t)) a).trans ha
  have r := (restrict_sum (w:=w) (subset_union_right (s₁:=s)) b).trans hb
  have e := (Fintype.linearIndependent_iffₛ.mp h _ _ (p.trans r.symm))
    ⟨k,mem_union.mpr (Or.inl hk)⟩
  by_contra hn
  exact nz (by simpa only [if_pos hk,if_neg hn] using e)

/-- A vector outside the selected axis needs a common additional active index (sec:incidence). -/
lemma other_index {j : I} (h : j ∈ s) (g : expansion F w s x)
    (k : ¬∃ a : F, a • w j = x) :
    ∃ l ∈ s, l ≠ j ∧ ∀ t : Finset I,
      LinearIndependent F (fun i : ↥(s ∪ t) => w i) → expansion F w t x → l ∈ t := by
  obtain ⟨a,ha⟩ := g
  by_cases e : ∃ l ∈ s, l ≠ j ∧ a l ≠ 0
  · obtain ⟨l,hl,n,b⟩ := e
    exact ⟨l,hl,n,fun _ m => forced m ha hl b⟩
  push Not at e
  apply False.elim
  apply k
  exact ⟨a j,(sum_eq_single_of_mem j h (f:=fun i => a i • w i)
    (fun i hi hn => by simp only [e i hi hn,zero_smul])).symm.trans ha⟩

#print axioms forced
#print axioms other_index
end MIPStar.GapFormal.ScalePrice.Incidence

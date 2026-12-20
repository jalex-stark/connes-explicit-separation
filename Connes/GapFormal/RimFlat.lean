import Connes.GapFormal.RimSample

/-! costpacked.tex. A nonzero dual coordinate vanishes on few vector samples. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype F] [Fintype V] in
/-- A nonzero linear functional onto the field is surjective (sec:packed). -/
lemma onto {x : Dual F V} (h : x ≠ 0) : Function.Surjective x := by
  obtain ⟨v,hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra! hv
    exact h (LinearMap.ext hv)
  exact fun a => ⟨(a / x v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩

/-- Compute the probability of vanishing on all samples in a chosen subset (sec:packed). -/
lemma vanishes (s : Finset I) {x : Dual F V} (h : x ≠ 0) :
    (U (I → V)).E (fun w => flag (∀ i, i ∈ s → x (w i) = 0)) =
    ((Fintype.card F:ℝ)⁻¹)^s.card := by
  have t (i : I) : (U V).E (fun v => flag (i ∈ s → x v = 0)) =
      if i ∈ s then (Fintype.card F:ℝ)⁻¹ else 1 := by
    by_cases hi : i ∈ s
    · simp only [hi,true_implies,ite_true]
      exact zero_mass x (map_add x) (onto h)
    · simp only [hi,false_implies,yes trivial,Draw.const,ite_false]
  rw [all (fun i v => i ∈ s → x v = 0)]
  simp only [t,← prod_filter,prod_const,filter_mem_eq_inter,univ_inter]

/-- Indices where the sampled vector lies in the kernel (sec:packed). -/
def zeros (x : Dual F V) (w : I → V) := univ.filter fun i => x (w i) = 0

/-- Bound the probability of at least the specified number of kernel hits (sec:packed). -/
lemma too_many (n : ℕ) {x : Dual F V} (h : x ≠ 0) :
    (U (I → V)).E (fun w => flag (n < (zeros x w).card)) ≤
      2^Fintype.card I*((Fintype.card F:ℝ)⁻¹)^n := by
  have k : (2:ℝ)^Fintype.card I = ↑(univ : Finset (Finset I)).card := by
    rw [card_univ,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  rw [k]
  apply union univ _ (fun s w => n < s.card ∧ ∀ i, i ∈ s → x (w i) = 0)
  · exact fun w e => ⟨zeros x w,mem_univ _,e,fun _ k => (mem_filter.mp k).2⟩
  · intro s _
    by_cases e : n < s.card
    · simp only [and_iff_right e]
      rw [vanishes s h]
      have b : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α:=F)
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ b) e.le
    · simp only [e,false_and,no not_false,Draw.const]
      positivity

#print axioms vanishes
#print axioms too_many
end MIPStar.GapFormal.ScalePrice.Incidence

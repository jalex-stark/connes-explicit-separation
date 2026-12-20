import Connes.GapFormal.RimPowers

/-! costpacked.tex. A simultaneous family of vectors for every slot. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
variable (q : Fintype.card F = 2^18) (m : Fintype.card V = Fintype.card F^176947200)

variable (C : Chart)

/-- The field-vector conditions, including independence within a slot (sec:packed). -/
structure Vectors (F V : Type) [Field F] [AddCommGroup V] [Module F V] (C : Chart) where
  w : Index → V
  free : ∀ s t, LinearIndependent F (fun j : ↥(active C.slots s ∪ active C.slots t) => w j)
  small : ∀ x : Dual F V, x ≠ 0 → (zeros x w).card ≤ 204781911

omit [Field F] [Fintype F] [Module F V] [Fintype V] [AddCommGroup V] in
/-- Place a witnessing pair in the full finite product (sec:packed). -/
private lemma product_mem {A : Type} [Fintype A] {P : A → A → Prop}
    (h : ∃ s t, P s t) : ∃ y ∈ (univ : Finset (A × A)), P y.1 y.2 := by
  obtain ⟨s,t,k⟩ := h
  exact ⟨(s,t),mem_univ _,k⟩

include m q

/-- Bound the chance of dependence on any required union of active sets (sec:packed). -/
lemma free_prob :
    (U (Index → V)).E (fun w => flag (∃ s t, dep F
      (active C.slots s ∪ active C.slots t) w)) ≤ 1/16 := by
  refine le_trans ?_ (independence_fee q m)
  have k : (296*296:ℝ) = ↑(univ : Finset (Label × Label)).card := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  rw [k]
  apply union univ _ (fun st => dep F (active C.slots st.1 ∪ active C.slots st.2))
  · intro w h
    exact product_mem (P:=fun s t => dep F (active C.slots s ∪ active C.slots t) w) h
  intro st _
  refine (singular F _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α:=F)
  exact pow_le_pow_right₀ h ((card_union_le _ _).trans
    (Nat.add_le_add (C.bound _) (C.bound _)))

/-- Bound the chance of too many zeros for any nonzero functional (sec:packed). -/
lemma small_prob [Fintype (Dual F V)] :
    (U (Index → V)).E (fun w => flag (∃ x : Dual F V, x ≠ 0 ∧
      204781911 < (zeros x w).card)) ≤ 1/16 := by
  refine le_trans ?_ (frequency_fee q m)
  have k : (Fintype.card V:ℝ) = ↑(univ : Finset (Dual F V)).card :=
    by rw [card_univ,Connes.Dinur.BridgeFourier.dual_card]
  rw [k]
  apply union univ _ (fun x w => x ≠ 0 ∧ 204781911 < (zeros x w).card)
  · exact fun _ ⟨x,h⟩ => ⟨x,mem_univ _,h⟩
  intro x _
  by_cases h : x = 0
  · simp only [h,ne_eq,not_true_eq_false,false_and,no not_false,Draw.const]
    positivity
  · simp only [and_iff_right h]
    have e := too_many (I:=Index) 204781911 h
    rw [Fintype.card_fin] at e
    exact e

/-- Choose a vector family meeting the independence and frequency conditions (sec:packed). -/
theorem choose_vectors : Nonempty (Vectors F V C) := by
  letI := Connes.Dinur.BridgeFourier.dualEnum F V
  obtain ⟨w,h,k⟩ := avoid_both _ _ ((add_le_add (free_prob q m C) (small_prob q m)).trans_lt
    (by norm_num))
  exact ⟨w,fun s t => Classical.byContradiction fun e => h ⟨s,t,e⟩,
    fun x hx => le_of_not_gt fun e => k ⟨x,hx,e⟩⟩

#print axioms choose_vectors
end MIPStar.GapFormal.ScalePrice.Incidence

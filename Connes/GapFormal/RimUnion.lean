import Connes.GapFormal.RimChart

/-! costpacked.tex. Finite union bound and independent nonidentical coordinate tests. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {I A : Type} [Fintype A] [Nonempty A]
local notation "U" => Draw.uniform

/-- Indicator of an event as a real number (sec:packed). -/
def flag (p : Prop) : ℝ := if p then 1 else 0

/-- An event that holds has indicator one (sec:packed). -/
lemma yes {p : Prop} (h : p) : flag p = 1 := if_pos h
/-- A false event has indicator zero (sec:packed). -/
lemma no {p : Prop} (h : ¬p) : flag p = 0 := if_neg h
/-- An indicator is nonnegative (sec:packed). -/
lemma nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

/-- Bound a union of events by the number of indices times a common rate (sec:packed). -/
lemma union (s : Finset I) (a : A → Prop) (b : I → A → Prop)
    (h : ∀ x, a x → ∃ i ∈ s, b i x) {z : ℝ}
    (g : ∀ i ∈ s, (U A).E (fun x => flag (b i x)) ≤ z) :
    (U A).E (fun x => flag (a x)) ≤ s.card*z := by
  calc
    _ ≤ (U A).E (fun x => ∑ i ∈ s, flag (b i x)) := by
      refine Draw.mono _ fun x => ?_
      by_cases e : a x
      · obtain ⟨i,hi,v⟩ := h x e
        exact (show flag (a x) = flag (b i x) by rw [yes e,yes v]).le.trans
          (single_le_sum (f:=fun i => flag (b i x)) (fun _ _ => nn _) hi)
      · rw [no e]
        exact sum_nonneg fun _ _ => nn _
    _ ≤ _ := by
      unfold Draw.E at g ⊢
      simp only [mul_sum]
      rw [sum_comm]
      exact (sum_le_sum g).trans_eq (by rw [sum_const,nsmul_eq_mul])

/-- Two events of total probability below one can both be avoided (sec:packed). -/
lemma avoid_both (a b : A → Prop)
    (h : (U A).E (fun x => flag (a x)) + (U A).E (fun x => flag (b x)) < 1) :
    ∃ x, ¬a x ∧ ¬b x := by
  by_contra! hn
  apply h.not_ge
  rw [← Draw.add]
  conv_lhs => rw [← (U A).const 1]
  refine Draw.mono _ fun x => ?_
  by_cases he : a x
  · rw [yes he]; exact le_add_of_nonneg_right (nn _)
  · rw [no he,yes (hn x he),zero_add]

variable [Fintype I] [DecidableEq I]

/-- Independent uniform coordinates factor the expectation of a product (sec:packed). -/
lemma independent (f : I → A → ℝ) :
    (U (I → A)).E (fun z => ∏ i, f i (z i)) = ∏ i, (U A).E (f i) := by
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,Fintype.prod_sum,Fintype.card_fun,
    Nat.cast_pow,← inv_pow,prod_mul_distrib,prod_const,card_univ]

/-- Compute the probability that every coordinate passes its own test (sec:packed). -/
lemma all (b : I → A → Prop) :
    (U (I → A)).E (fun z => flag (∀ i, b i (z i))) =
    ∏ i, (U A).E (fun a => flag (b i a)) := by
  rw [← independent (fun i a => flag (b i a))]
  refine Draw.cong _ fun z => ?_
  by_cases h : ∀ i, b i (z i)
  · rw [yes h,prod_eq_one (fun i _ => yes (h i))]
  · rw [no h]
    obtain ⟨i,h⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (no h)).symm

#print axioms union
#print axioms avoid_both
#print axioms all
end MIPStar.GapFormal.ScalePrice.Incidence

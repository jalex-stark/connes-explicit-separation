import Connes.Dinur.BridgeFiber.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
A fiber is a finite subset of the original index set. All distributions live
on the original index set, so that indices outside the fiber receive zero mass.
A sample can be any finite probability law, including one with null outcomes.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

def present (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

def uniformOn (S : Finset I) (i : I) : ℝ := present S i / S.card

/-- The exact coefficient for a sample of size t from n points. -/
def coefficient (n t : ℕ) : ℝ := ((n : ℝ) / t - 1) / (n - 1 : ℝ)

def hits (p : Ω → ℝ) (T : Ω → Finset I) (i : I) : ℝ :=
  ∑ o, p o * present (T o) i

def pairs (p : Ω → ℝ) (T : Ω → Finset I) (i j : I) : ℝ :=
  ∑ o, p o * (present (T o) i * present (T o) j)

/-- A fixed-size sample from S. The support S can vary with the flag. -/
structure Sample (p : Ω → ℝ) (S : Finset I) (T : Ω → Finset I) (t : ℕ) : Prop where
  pos : ∀ o, 0 ≤ p o
  total : ∑ o, p o = 1
  large : 1 < S.card
  size_pos : 0 < t
  subset : ∀ o, T o ⊆ S
  size : ∀ o, (T o).card = t

variable {p : Ω → ℝ} {S : Finset I} {T : Ω → Finset I} {t : ℕ}

theorem present_sum (S : Finset I) : ∑ i, present S i = (S.card : ℝ) := by
  calc
    _ = ∑ i ∈ S, present S i :=
      (sum_subset (subset_univ S) fun i _ hi => by simp [present, hi]).symm
    _ = ∑ _i ∈ S, (1 : ℝ) := sum_congr rfl fun i hi => by simp [present, hi]
    _ = _ := by simp

omit [Fintype I] in
theorem uniformOn_nonneg (S : Finset I) (i : I) : 0 ≤ uniformOn S i := by
  unfold uniformOn present
  split <;> positivity

theorem uniformOn_total (hn : 0 < S.card) : ∑ i, uniformOn S i = 1 := by
  unfold uniformOn
  rw [← sum_div, present_sum, div_self]
  exact_mod_cast hn.ne'

theorem coefficient_nonneg {n t : ℕ} (hn : 1 < n) (ht : 0 < t) (htn : t ≤ n) :
    0 ≤ coefficient n t := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  apply div_nonneg _ (sub_nonneg.mpr hn'.le)
  exact sub_nonneg.mpr ((one_le_div ht').mpr (by exact_mod_cast htn))

omit [Fintype I] in
theorem pairs_diag (p : Ω → ℝ) (T : Ω → Finset I) (i : I) :
    pairs p T i i = hits p T i := by
  unfold pairs hits
  refine sum_congr rfl fun o _ => ?_
  unfold present
  split <;> simp

namespace Sample

omit [Fintype I] [DecidableEq I] in
theorem size_le (h : Sample p S T t) : t ≤ S.card := by
  have hn : (∑ o, p o) ≠ 0 := by rw [h.total]; exact one_ne_zero
  obtain ⟨o, _, _⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [← h.size o]
  exact card_le_card (h.subset o)

omit [Fintype I] in
theorem absent (h : Sample p S T t) {i : I} (hi : i ∉ S) (o : Ω) :
    present (T o) i = 0 := by
  exact if_neg (fun h' => hi (h.subset o h'))

omit [Fintype I] in
theorem first_div (h : Sample p S T t) (i : I) :
    (∑ o, p o * uniformOn (T o) i) = hits p T i / t := by
  rw [hits, sum_div]
  exact sum_congr rfl fun o _ => by rw [uniformOn, h.size, mul_div_assoc]

omit [Fintype I] in
theorem second_div (h : Sample p S T t) (i j : I) :
    (∑ o, p o * (uniformOn (T o) i * uniformOn (T o) j)) =
      pairs p T i j / ((t : ℝ) * t) := by
  rw [pairs, sum_div]
  refine sum_congr rfl fun o _ => ?_
  rw [uniformOn, uniformOn, h.size, div_mul_div_comm, ← mul_div_assoc]

end Sample

/-- Raw inclusion probabilities imply the two normalized moments on the ambient index set. -/
theorem design_of_inclusions (h : Sample p S T t)
    (one : ∀ i ∈ S, hits p T i = (t : ℝ) / S.card)
    (two : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      pairs p T i j = (t : ℝ) * (t - 1 : ℝ) / (S.card * (S.card - 1 : ℝ))) :
    Design p (uniformOn S) (fun o => uniformOn (T o)) (coefficient S.card t) := by
  have hn : 1 < (S.card : ℝ) := by exact_mod_cast h.large
  have ht : 0 < (t : ℝ) := by exact_mod_cast h.size_pos
  have hn0 : 0 < (S.card : ℝ) := zero_lt_one.trans hn
  have hn1 : 0 < (S.card : ℝ) - 1 := sub_pos.mpr hn
  refine ⟨h.pos, h.total, uniformOn_nonneg S, uniformOn_total (zero_lt_one.trans h.large),
    fun o => uniformOn_nonneg (T o),
    fun o => uniformOn_total (by rw [h.size]; exact h.size_pos), ?_, ?_,
    coefficient_nonneg h.large h.size_pos h.size_le⟩
  · intro i
    rw [h.first_div]
    by_cases hi : i ∈ S
    · rw [one i hi]
      simp only [uniformOn, present, hi, if_true]
      field_simp
    · have hz : hits p T i = 0 := by simp [hits, h.absent hi]
      simp [hz, uniformOn, present, hi]
  · intro i j
    rw [h.second_div]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · by_cases hij : i = j
        · subst j
          rw [pairs_diag, one i hi, if_pos rfl]
          simp only [uniformOn, present, hi, if_true, coefficient]
          field_simp
          ring
        · rw [two i hi j hj hij, if_neg hij]
          simp only [uniformOn, present, hi, hj, if_true, coefficient]
          field_simp
          ring
      · have hij : i ≠ j := fun he => hj (he ▸ hi)
        have hz : pairs p T i j = 0 := by simp [pairs, h.absent hj]
        simp [hz, hij, uniformOn, present, hj]
    · have hz : pairs p T i j = 0 := by simp [pairs, h.absent hi]
      simp [hz, uniformOn, present, hi]

#print axioms design_of_inclusions

end MIPStar.Connes.Dinur.BridgeFiber

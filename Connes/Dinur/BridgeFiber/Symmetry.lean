import Connes.Dinur.BridgeFiber.Balanced

/-!
Two-transitivity here concerns the distribution of samples. For any two
ordered pairs of distinct points there is a probability-preserving reindexing
of the randomness carrying the two membership events to the other two.
No uniformity over the entire powerset is required.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
  {p : Ω → ℝ} {S : Finset I} {T : Ω → Finset I} {t : ℕ}

def TwoTransitive (p : Ω → ℝ) (S : Finset I) (T : Ω → Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k ∈ S, ∀ l ∈ S, k ≠ l →
    ∃ e : Equiv.Perm Ω, (∀ o, p (e o) = p o) ∧
      (∀ o, k ∈ T (e o) ↔ i ∈ T o) ∧ (∀ o, l ∈ T (e o) ↔ j ∈ T o)

namespace Sample

theorem sum_hits (h : Sample p S T t) :
    ∑ i ∈ S, hits p T i = (t : ℝ) := by
  calc
    _ = ∑ i, hits p T i :=
      sum_subset (subset_univ S) fun i _ hi => by simp [hits, h.absent hi]
    _ = _ := by
      unfold hits
      rw [sum_comm]
      simp_rw [← mul_sum, present_sum, h.size]
      rw [← sum_mul, h.total, one_mul]

theorem sum_pairs (h : Sample p S T t) (i : I) :
    ∑ j ∈ S, pairs p T i j = hits p T i * t := by
  calc
    _ = ∑ j, pairs p T i j :=
      sum_subset (subset_univ S) fun j _ hj => by simp [pairs, h.absent hj]
    _ = _ := by
      unfold pairs hits
      rw [sum_comm, sum_mul]
      simp_rw [← mul_sum, present_sum, h.size, mul_assoc]

end Sample

namespace TwoTransitive

omit [Fintype I] in
theorem hits_eq (sym : TwoTransitive p S T) (large : 1 < S.card)
    {i k : I} (hi : i ∈ S) (hk : k ∈ S) : hits p T i = hits p T k := by
  obtain ⟨j, hj, hji⟩ := exists_mem_ne large i
  obtain ⟨l, hl, hlk⟩ := exists_mem_ne large k
  obtain ⟨e, hp, hik, _⟩ := sym i hi j hj hji.symm k hk l hl hlk.symm
  unfold hits
  rw [← Equiv.sum_comp e (fun o => p o * present (T o) k)]
  simp only [hp, present, hik]

omit [Fintype I] in
theorem pairs_eq (sym : TwoTransitive p S T)
    {i j k l : I} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hk : k ∈ S) (hl : l ∈ S) (hkl : k ≠ l) :
    pairs p T i j = pairs p T k l := by
  obtain ⟨e, hp, hik, hjl⟩ := sym i hi j hj hij k hk l hl hkl
  unfold pairs
  rw [← Equiv.sum_comp e (fun o => p o * (present (T o) k * present (T o) l))]
  simp only [hp, present, hik, hjl]

end TwoTransitive

/-- Derive the inclusion probability by counting the fixed sample size. -/
theorem inclusion_one (h : Sample p S T t)
    (sym : ∀ i ∈ S, ∀ k ∈ S, hits p T i = hits p T k)
    (i : I) (hi : i ∈ S) : hits p T i = (t : ℝ) / S.card := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast zero_lt_one.trans h.large
  rw [eq_div_iff hn.ne', mul_comm]
  calc
    _ = ∑ _j ∈ S, hits p T i := by simp
    _ = ∑ j ∈ S, hits p T j := sum_congr rfl fun j hj => sym i hi j hj
    _ = _ := h.sum_hits

/-- Count the remaining sample points after singling out the first. -/
theorem inclusion_two (h : Sample p S T t)
    (one : ∀ i ∈ S, hits p T i = (t : ℝ) / S.card)
    (sym : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k ∈ S, i ≠ k →
      pairs p T i j = pairs p T i k)
    (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) (hij : i ≠ j) :
    pairs p T i j = (t : ℝ) * (t - 1 : ℝ) / (S.card * (S.card - 1 : ℝ)) := by
  have hn : 1 < (S.card : ℝ) := by exact_mod_cast h.large
  have hn0 : 0 < (S.card : ℝ) := zero_lt_one.trans hn
  have hn1 : 0 < (S.card : ℝ) - 1 := sub_pos.mpr hn
  have he : ((S.card : ℝ) - 1) * pairs p T i j = hits p T i * (t - 1 : ℝ) := by
    calc
      _ = ∑ _k ∈ S.erase i, pairs p T i j := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub h.large.le, Nat.cast_one]
      _ = ∑ k ∈ S.erase i, pairs p T i k := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨hne, hk'⟩ := mem_erase.mp hk
        exact sym i hi j hj hij k hk' hne.symm
      _ = ∑ k ∈ S, pairs p T i k - pairs p T i i := by rw [sum_erase_eq_sub hi]
      _ = _ := by rw [h.sum_pairs, pairs_diag, mul_sub, mul_one]
  rw [one i hi] at he
  calc
    _ = ((t : ℝ) / S.card * (t - 1 : ℝ)) / (S.card - 1 : ℝ) := by
      rw [eq_div_iff hn1.ne', mul_comm]
      exact he
    _ = _ := by field_simp

/-- A more general interface for distributions with equal inclusion masses,
even when no explicit permutation of the randomness is available. -/
theorem design_of_balanced (h : Sample p S T t)
    (one : ∀ i ∈ S, ∀ k ∈ S, hits p T i = hits p T k)
    (two : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k ∈ S, i ≠ k →
      pairs p T i j = pairs p T i k) :
    Design p (uniformOn S) (fun o => uniformOn (T o)) (coefficient S.card t) :=
  design_of_inclusions h (inclusion_one h one) (inclusion_two h (inclusion_one h one) two)

theorem design_of_twoTransitive (h : Sample p S T t) (sym : TwoTransitive p S T) :
    Design p (uniformOn S) (fun o => uniformOn (T o)) (coefficient S.card t) :=
  design_of_balanced h (fun _ hi _ hk => sym.hits_eq h.large hi hk)
    (fun _ hi _ hj hij _ hk hik => sym.pairs_eq hi hj hij hi hk hik)

#print axioms inclusion_one
#print axioms inclusion_two
#print axioms design_of_balanced
#print axioms design_of_twoTransitive

end MIPStar.Connes.Dinur.BridgeFiber

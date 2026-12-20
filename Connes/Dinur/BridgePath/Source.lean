import Connes.Dinur.BridgePath.Counting

/-! The three nonzero binary masks of each list entry. Only the support
count of each nontrivial character is needed for the small-bias argument. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

variable {J U : Type}

private def atom (x y : U) : ℝ := by classical exact if x = y then 1 else 0

private theorem atom_mean [Fintype U] (x : U) (F : U → ℝ) :
    (∑ y, atom x y * F y) = F x := by
  classical
  simp [atom]

/-- The two columns of each binary map, indexed by positions in the list.
Repeated list entries are allowed. -/
structure Source (J U : Type) where
  left : J → U
  right : J → U

namespace Source
variable [Fintype J] [Fintype U] [AddGroup U] (D : Source J U)

def p (u : U) : ℝ :=
  ∑ j, unif j * ((atom (D.left j) u + atom (D.right j) u + atom (D.left j + D.right j) u) / 3)

omit [Fintype U] in
theorem nn (u : U) : 0 ≤ D.p u := by
  refine sum_nonneg fun j _ => mul_nonneg (unif_nn _) ?_
  have ha (x : U) : 0 ≤ atom x u := by unfold atom; split <;> norm_num
  exact div_nonneg (add_nonneg (add_nonneg (ha _) (ha _)) (ha _)) (by norm_num)

theorem mean (F : U → ℝ) :
    (∑ u, D.p u * F u) =
      ∑ j, unif j * ((F (D.left j) + F (D.right j) + F (D.left j + D.right j)) / 3) := by
  simp only [p, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, div_mul_eq_mul_div, add_mul, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_add_distrib, atom_mean]

variable [Nonempty J]

theorem total : ∑ u, D.p u = 1 := by
  have h := D.mean (fun _ => 1)
  norm_num [unif_total J] at h
  exact h

def active (f : U → Bool) (j : J) : Bool := f (D.left j) || f (D.right j)

def Good (d : ℕ) : Prop :=
  ∀ f : U → Bool, Parity f → (∃ u, f u = true) →
    d ≤ (univ.filter (fun j => D.active f j)).card

def beta (J : Type) [Fintype J] (d : ℕ) : ℝ :=
  max (1/3) (1 - 4 * d / (3 * Fintype.card J))

private theorem three (s t : Bool) (w : ℝ) :
    w * (((if s then (1 : ℝ) else 0) + (if t then 1 else 0) +
      (if s ^^ t then 1 else 0)) / 3) = 2/3 * (if s || t then w else 0) := by
  cases s <;> cases t <;> norm_num <;> ring

omit [Nonempty J] in
theorem frequency {f : U → Bool} (hf : Parity f) :
    freq D.p f = 2/3 * freq unif (D.active f) := by
  have h := D.mean (fun u => if f u then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [freq, h, freq, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hf (D.left j) (D.right j)]
  exact three _ _ _

theorem upper {f : U → Bool} (hf : Parity f) : freq D.p f ≤ 2/3 := by
  rw [D.frequency hf]
  linarith only [freq_le_one (D.active f)]

theorem lower {d : ℕ} (hgood : D.Good d) {f : U → Bool} (hf : Parity f)
    (hn : ∃ u, f u = true) : (1-beta J d) / 2 ≤ freq D.p f := by
  have hj : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have activeFrac : (d : ℝ) / Fintype.card J ≤ freq unif (D.active f) := by
    rw [freq_card]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hgood f hf hn) hj.le
  have hβ : 1 - 4 * (d : ℝ) / (3 * Fintype.card J) ≤ beta J d := le_max_right _ _
  have hd : 4 * (d : ℝ) / (3 * Fintype.card J) = 4/3 * (d / (Fintype.card J : ℝ)) := by
    field_simp
  rw [hd] at hβ
  rw [D.frequency hf]
  linarith only [hβ, activeFrac]

/-- Both sampled sign probabilities dominate (1-β) times the corresponding
uniform probabilities. The trivial character is handled separately. -/
theorem dominates {d : ℕ} (hgood : D.Good d) {f : U → Bool} (hf : Parity f) :
    Dominates D.p unif (1-beta J d) f := by
  have hb : 1/3 ≤ beta J d := le_max_left _ _
  by_cases h : ∃ u, f u = true
  · constructor
    · rw [parity_half hf h]
      linarith only [D.lower hgood hf h]
    · rw [freq_not D.total, freq_not (unif_total U), parity_half hf h]
      linarith only [hb, D.upper hf]
  · push Not at h
    have hz : ∀ u, f u = false := fun u => Bool.eq_false_iff.mpr (h u)
    constructor
    · simp only [freq_zero hz, mul_zero, le_refl]
    · rw [freq_not D.total, freq_not (unif_total U), freq_zero hz, freq_zero hz]
      linarith only [hb]

#print axioms upper
#print axioms dominates
end Source
end MIPStar.Connes.Dinur.BridgePath

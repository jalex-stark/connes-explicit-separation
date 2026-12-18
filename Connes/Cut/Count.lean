module

public import Connes.CrownCycle
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
/-! SQUARES §4, weighting the cut by the actual multiplicities in the program.
Each name gets one slot for each of its possible occurrences in a single row.
The finite combinatorics are kernel checks on the actual list of 41 words. -/

namespace MIPStar.Connes.Cut

open Crown Finset

/-- Maximum number of occurrences of each name in a single row. -/
def weight (j : Fin 27) : ℕ :=
  match j with
  | 0 | 1 | 3 | 20 => 3
  | 2 | 4 | 5 | 6 | 7 | 8 | 10 | 12 | 13 | 16 | 18 | 19 => 2
  | _ => 1

/-- Either traversal of a letter consumes one slot. -/
def occurrences (j : Fin 27) : List Token → ℕ
  | [] => 0
  | t :: w => (if j = t.1 then 1 else 0) + occurrences j w

set_option maxRecDepth 8192

theorem occurrences_le :
    ∀ i : Fin 41, ∀ j : Fin 27, occurrences j (words i) ≤ weight j := by decide +kernel

theorem words_short : ∀ i : Fin 41, (words i).length ≤ 4 := by decide +kernel

abbrev Slot := Σ j : Fin 27, Fin (weight j)

theorem card_slot : Fintype.card Slot = 47 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide +kernel

/-- Linear cost of a word. The same bound works for positive and inverse letters. -/
noncomputable def fee (g : Fin 27 → ℝ) : List Token → ℝ
  | [] => 0
  | t :: w => g t.1 + fee g w

theorem fee_eq (g : Fin 27 → ℝ) (w : List Token) :
    fee g w = ∑ j, occurrences j w * g j := by
  induction w with
  | nil => simp [fee, occurrences]
  | cons t w ih =>
    simp only [fee, occurrences, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true, ih]

/-- Each occurrence in a row is paid for by a distinct slot. -/
theorem fee_le_slots (g : Fin 27 → ℝ) (hg : ∀ i, 0 ≤ g i) (i : Fin 41) :
    fee g (words i) ≤ ∑ j : Slot, g j.1 := by
  rw [fee_eq, Fintype.sum_sigma]
  refine sum_le_sum fun j _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (occurrences_le i j)) (hg j)

/-- Sum together the nonnegative squares (g_j - a)² over one word. -/
private theorem fee_variance (g : Fin 27 → ℝ) (w : List Token) (a : ℝ) :
    2 * a * fee g w ≤ fee (fun i => g i ^ 2) w + w.length * a^2 := by
  induction w with
  | nil => simp [fee]
  | cons t w ih =>
    rw [fee, fee, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, sq_nonneg (g t.1 - a)]

/-- Cauchy–Schwarz on a four-letter word, allowing shorter rows. -/
theorem fee_sq (g : Fin 27 → ℝ) (i : Fin 41) :
    fee g (words i) ^ 2 ≤ 4 * ∑ j : Slot, g j.1 ^ 2 := by
  let a := fee g (words i) / 4
  have hv := fee_variance g (words i) a
  have hl : ((words i).length : ℝ) ≤ 4 := by exact_mod_cast words_short i
  have ht := mul_le_mul_of_nonneg_right hl (sq_nonneg a)
  have hb := fee_le_slots (fun j => g j ^ 2) (fun _ => sq_nonneg _) i
  dsimp only [a] at hv ht
  linarith only [hv, ht, hb]

/-- Include a residual z in the same bound, charging its squared norm four times. -/
theorem fee_with_residual (g : Fin 27 → ℝ) (i : Fin 41) (z : ℝ) :
    (fee g (words i) + z)^2 ≤ 17/4 * ((∑ j : Slot, g j.1 ^ 2) + 4*z^2) := by
  linarith only [fee_sq g i, sq_nonneg (fee g (words i) - 16*z)]

#print axioms occurrences_le
#print axioms card_slot
#print axioms fee_with_residual

end MIPStar.Connes.Cut

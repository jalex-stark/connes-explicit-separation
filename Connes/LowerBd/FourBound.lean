import Connes.LowerBd.Detector

/-!
# Quantitative four-binary obstruction
-/

namespace MIPStar.LowerBd.Four
noncomputable section
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Y D : Type*} [Fintype D]

/-- Each assignment has a defeating question, with arbitrary replies and a failure
budget. The assignment may select a different coordinate for every reply. -/
def Refuted (A : Family H) (F : Y → Row D H) (u : H) (L : ℝ) : Prop :=
  ∀ s : Signs, ∃ (y : Y) (i : D → Fin 4), (∀ d, Local A ((F y).op d)) ∧
    ∑ d, sq ((F y).op d) (u + obs A s (i d) u) ≤ 16 * L

variable {A : Family H} {F : Y → Row D H} {u : H} {L : ℝ}

theorem refuted_upper (h : Refuted A F u L) (s : Signs) :
    sq 1 (residual A s u) / 4 ≤
      (∑ j, sq 1 (part A s j u)) - sq 1 (mainVec A s u) +
      (1/320) * sq 1 (mainVec A s u) + 11556 * (16*L) := by
  obtain ⟨y, i, hp, he⟩ := h s
  have hb := sum_le_sum (s := univ) fun d _ => (hp d).upper s (i d) u
  rw [← sum_div, sq_sum, (F y).total, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    sum_comm] at hb
  simp only [← mul_sum, sq_sum, (F y).total] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num)))

theorem refuted_lower (h : Refuted A F u L) (s : Signs) :
    bil 1 u (u + full A s u) ≤ sq 1 u/2 + 16*(16*L) +
      ((∑ j, sq 1 (residual A (toggle j s) u)) + sq 1 (residual A s u))/8 := by
  obtain ⟨y, i, hp, he⟩ := h s
  have hb := sum_le_sum (s := univ) fun d _ => (hp d).lower_all s (i d) u
  rw [sum_bil_op, (F y).total, sum_add_distrib, sum_add_distrib, ← sum_div,
    ← sum_div, sum_add_distrib, sum_comm] at hb
  simp only [← mul_sum, sq_sum, (F y).total] at hb
  exact hb.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (by norm_num))) le_rfl)

theorem sum_flips (f : Signs → ℝ) :
    ∑ s, ∑ j, f (toggle j s) = 4 * ∑ s, f s := by
  rw [sum_comm]
  simp only [sum_toggle, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

theorem refuted_mean_lower (h : Refuted A F u L) (hu : sq 1 u = 1) :
    16 ≤ 8 + 4096 * L + 5/8 * ∑ s, sq 1 (residual A s u) := by
  have hp := sum_le_sum (s := univ) fun s _ => refuted_lower h s
  simp only [bil_add, sum_add_distrib, ← sum_div, sum_flips (fun s => sq 1 (residual A s u)),
    avg_linear, add_zero, sum_const, card_univ, nsmul_eq_mul] at hp
  have he : bil 1 u u = 1 := hu
  rw [he, hu, show Fintype.card Signs = 16 by decide] at hp
  norm_num at hp
  linarith only [hp]

theorem refuted_mean_upper (h : Refuted A F u L) (hu : sq 1 u = 1) :
    (∑ s, sq 1 (residual A s u)) / 4 ≤ 8/5 + 2958336 * L := by
  have hp := sum_le_sum (s := univ) fun s _ => refuted_upper h s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul] at hp
  have hq := main_le A u
  rw [sum_const, card_univ, nsmul_eq_mul, hu] at hq
  rw [show Fintype.card Signs = 16 by decide] at hp hq
  norm_num at hp hq
  linarith only [hp, hq, parts_le A u]

/-- The numerical obstruction, on an arbitrary Hilbert space. -/
theorem four_cost (h : Refuted A F u L) (hu : sq 1 u = 1) : 1 ≤ 1849984 * L := by
  linarith only [refuted_mean_lower h hu, refuted_mean_upper h hu]

end
end MIPStar.LowerBd.Four

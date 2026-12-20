import Connes.GapFormal.ActiveCounts
import Connes.GapFormal.Covariance

/-! Dinur/paper/costrest.tex eq:inspect. Use the actual survival conditional
on the visible draw to take the covariance. Integrating out any remaining
role randomness can only lower the variance of the tilt. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Connes.Dinur Finset
set_option maxHeartbeats 900000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (a : Active X Y) (S : Play n X Y A B ι κ)
  (w : X → Y → ℝ) {q : ℝ}

/-- The probability of passing the inspections given both question words (eq:inspect). -/
def conditional (q : ℝ) (z : Sample n X Y) :=
  ∑ u, ∑ v, S.corr (fun i => (z i).1) (fun i => (z i).2) u v *
    Coin.pass (a.word z) (checks G z u v) q

/-- Survival conditional on all questions remains a probability (eq:inspect). -/
lemma conditional_bounds (hq : q ∈ Set.Icc (0:ℝ) 1) (z : Sample n X Y) :
    conditional G a S q z ∈ Set.Icc (0:ℝ) 1 := by
  have h (u v) := Coin.pass_bounds _ (checks G z u v) q (a.word_bounds z) hq
  constructor
  · exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (S.corr_isProb.nonneg ..) (h u v).1
  · rw [← S.corr_isProb.sum_eq_one (fun i => (z i).1) (fun i => (z i).2)]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_of_le_one_right (S.corr_isProb.nonneg ..) (h u v).2

/-- Sum of the unnormalized surviving masses after changing one position (eq:inspect). -/
def weighted (q : ℝ) :=
  expect G fun z => conditional G a S q z * ∑ i, w (z i).1 (z i).2

/-- Evaluate the weighted survival by summing all local weights on the same play (eq:inspect). -/
theorem weighted_eq (q : ℝ) :
    weighted G a S w q = playMean G S (fun z u v =>
      Coin.pass (a.word z) (checks G z u v) q * ∑ i, w (z i).1 (z i).2) := by
  simp only [weighted,conditional,playMean,Finset.sum_mul,mul_assoc]

/-- Nonnegative local weights give nonnegative weighted survival (eq:inspect). -/
theorem weighted_nn (hq : q ∈ Set.Icc (0:ℝ) 1) (hw : ∀ x y, 0 ≤ w x y) :
    0 ≤ weighted G a S w q := by
  rw [weighted_eq]
  exact playMean_nonneg _ _ fun z u v =>
    mul_nonneg (Coin.pass_bounds _ _ q (a.word_bounds z) hq).1 (sum_nonneg fun _ _ => hw ..)

/-- Exact divisor n since the inspections now act independently by slot. There is no factor
depending on the realized number inspected (eq:inspect). -/
theorem paid_covariance (ht : G.total ≠ 0) (hn : 0 < n)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hw : avg G w = 1)
    {σ : ℝ} (hv : avg G (fun x y => (1-w x y)^2) ≤ σ) :
    let p := passed G a S q
    n*(p-weighted G a S w q/n)^2 ≤ σ*(p*(1-p)) := by
  let p := passed G a S q
  have e : expect G (fun z => conditional G a S q z *
      fluctuation (fun x y => 1-w x y) univ z) = (n:ℝ)*p-weighted G a S w q := by
    change _ = n * expect G (conditional G a S q) - _
    rw [weighted,← expect_scale,← expect_sub]
    congr 1
    funext z
    rw [fluctuation,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    ring
  have h := covariance G ht (Nat.zero_le n) w hw hv (fun _ => conditional G a S q)
    (fun _ => conditional_bounds G a S hq)
  simp only [mixed,layer_zero,compl_empty,e,Nat.cast_zero,sub_zero] at h
  have hm : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hm
  change (n:ℝ)*(n*(p-weighted G a S w q/n)^2) ≤ _
  rw [← mul_assoc,← sq,← mul_pow,mul_sub,mul_div_cancel₀ _ hm.ne']
  exact h.trans_eq (by rw [mul_assoc]; rfl)

#print axioms conditional_bounds
#print axioms weighted_eq
#print axioms paid_covariance
end MIPStar.GapFormal.ScalePrice

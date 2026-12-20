import Connes.GapFormal.FactorsRates

/-! PRODUCT_CODE.md §2, correl.tex eq:correl. Unsquared recurrence for distinct factors. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Real
variable {j : ℕ} {ι κ : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] {G : ∀ i, Game (X i) (Y i) (A i)
  (B i)} {ρ δ : ℝ} (S : Play X Y A B ι κ)

/-- The sharp unsquared recurrence of eq:correl, for the actual uniform-set
probabilities of any finite strategy of any length. -/
theorem correlated_step (cmp : ∀ i, Comparison (G i)) (ht : ∀ i, (G i).total ≠ 0)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (hj : j < n) (hp : 0 < chances G S j) :
    √δ ≤ √(1 - chances G S (j+1) / chances G S j) +
      √((2/(1-ρ)) * (-Real.log (chances G S j)) / ((n:ℝ) - j)) := by
  have he := (chances_mono S G (Nat.zero_le j)).trans_eq (chances_zero S ht)
  have hv : 0 ≤ -Real.log (chances G S j) := neg_nonneg.mpr (Real.log_nonpos hp.le he)
  have hj' : (j:ℝ) < n := by exact_mod_cast hj
  apply roots hd
  · exact sub_nonneg.mpr ((div_le_one hp).mpr (chances_mono S G (Nat.le_succ _)))
  · exact div_nonneg (mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hu.le)) hv)
      (sub_nonneg.mpr hj'.le)
  exact fun _ ha hb => normalized_rate S cmp ht hq hd mc hr hu ha hb hj hp

#print axioms correlated_step

end MIPStar.GapFormal.Independent

import Connes.Dinur.BridgeJoin.Trial

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Transfer a fixed-play missed-failure estimate through the common
two-sided rank restriction. No restriction is imposed on the exposure
matrices. -/
open BridgeFiber
variable {Ω L R : Type} [Fintype Ω] [Fintype L] [Fintype R]

theorem dominated {p : L → ℝ} {q : R → ℝ} {a : Ω → L → ℝ} {b : Ω → R → ℝ}
    {c d δ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ha : ∀ ω l, 0 ≤ a ω l) (hb : ∀ ω u, 0 ≤ b ω u)
    (hpa : ∀ ω l, a ω l ≤ p l / c) (hqb : ∀ ω u, b ω u ≤ q u / d)
    (tag : Ω → Prop) [DecidablePred tag] (z : L → R → ℝ) (hz : ∀ l u, 0 ≤ z l u)
    (h : (∑ ω, fair Ω ω * (if tag ω then 1 else 0)) * (∑ l, p l * ∑ u, q u * z l u)
      ≤ δ * (1 - ∑ ω, fair Ω ω * (if tag ω then 1 else 0))) :
    (∑ ω, fair Ω ω * (if tag ω then (∑ l, a ω l * ∑ u, b ω u * z l u) else 0))
      ≤ δ / (c*d) * (1 - ∑ ω, fair Ω ω * (if tag ω then 1 else 0)) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hd)]
  refine le_trans ?_ h
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (fair_nonneg ω)
  split
  · rw [one_mul, Finset.sum_mul]
    refine sum_le_sum fun l _ => ?_
    simp only [Finset.mul_sum,Finset.sum_mul]
    refine sum_le_sum fun u _ => ?_
    calc
      _ = ((a ω l * c) * (b ω u * d)) * z l u := by ring
      _ ≤ (p l * q u) * z l u := by
        have h₁ := (le_div_iff₀ hc).mp (hpa ω l)
        have h₂ := (le_div_iff₀ hd).mp (hqb ω u)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (mul_nonneg (hb ω u) hd.le)
          ((mul_nonneg (ha ω l) hc.le).trans h₁)) (hz _ _)
      _ = _ := by ring
  · simp

theorem kernel_one {a : L → ℝ} {b : R → ℝ} (ha : ∑ l, a l = 1)
    (hb : ∑ u, b u = 1) (z : L → R → Bool) (h : ∀ l u, a l ≠ 0 → b u ≠ 0 → z l u = true) :
    (∑ l, a l * ∑ u, b u * (if z l u then (1 : ℝ) else 0)) = 1 := by
  refine Eq.trans ?_ ha
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : a l = 0
  · simp [hl]
  have eq : (∑ u, b u * (if z l u then (1 : ℝ) else 0)) = 1 := by
    refine Eq.trans ?_ hb
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : b u = 0
    · simp [hu]
    · simp [h l u hl hu]
  rw [eq,mul_one]

#print axioms dominated
#print axioms kernel_one
end MIPStar.Connes.Dinur.BridgeJoin

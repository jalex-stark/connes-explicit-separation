import Connes.GapFormal.PlaneRates

/-! costlines.tex. Relative distance of two univariate polynomial words. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

open Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]
local notation "μ" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

/-- Minimum relative distance from the polynomial degree bound (sec:planes). -/
def sep (F : Type) [Fintype F] (d : ℕ) : ℝ := 1 - (d:ℝ)/Fintype.card F

/-- The relative distance parameter is at most one (sec:planes). -/
lemma sep_le (F : Type) [Fintype F] (d : ℕ) : sep F d ≤ 1 :=
  sub_le_self _ (by positivity)

/-- Distinct bounded polynomials differ on at least the required fraction (sec:planes). -/
lemma far {p q : F[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (h : p ≠ q) :
    sep F d ≤ (μ).E (fun t => δ₀ (p.eval t) (q.eval t)) := by
  have z := root_set (sub_ne_zero.mpr h)
    ((natDegree_sub_le p q).trans (max_le hp hq))
  have k (t : F) : δ₀ (p.eval t) (q.eval t) =
      1-(if (p-q).eval t = 0 then 1 else 0) := by
    by_cases e : p.eval t = q.eval t <;>
      simp [Grove.Decode.miss,e,eval_sub,sub_eq_zero]
  simp only [k,Draw.sub,Draw.const,sep]
  apply sub_le_sub_left
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by positivity)

/-- A different polynomial row incurs the relative distance on that row (sec:planes). -/
lemma separation {r s : F → F[X]} (hr : Bounds d r) (hs : Bounds d s) (y : F) :
    sep F d * cuts r s y ≤ cost (cells r) (cells s) y := by
  unfold cuts Grove.Decode.miss
  split
  · rw [mul_zero]; exact cost_nn _ _ _
  next h =>
    rw [mul_one]
    exact far (hr y) (hs y) h

#print axioms far
#print axioms separation
end MIPStar.GapFormal.ScalePrice.Plane

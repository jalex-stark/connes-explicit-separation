import Connes.Phase3Obstruction.PrismPath

/-!
A modified threshold density. In the lower tail it first rises with unit
slope and then falls steeply to a plateau at c. It never exceeds the
triangular coarea density. Linear costs require only a bound on averages
from zero, since the charge of a threshold projection is nonincreasing.
-/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open AltPort Crown Weighted MeasureTheory
open Set (Icc)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 810000

noncomputable def density (c t : ℝ) := min (shade t) (max c (199*c-99*t))
noncomputable def mass (c : ℝ) := c*(1-101/200*c)-1/10000

variable {c : ℝ}

theorem continuousDensity (c : ℝ) : Continuous (density c) :=
  shadeContinuous.min (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)))

theorem integrate (hc : 1/100 ≤ c) (hu : c ≤ 1/4) :
    (∫ t in (1/100:ℝ)..99/100, density c t) = mass c := by
  have l : (∫ t in (1/100:ℝ)..199/100*c, density c t) = ∫ t in (1/100:ℝ)..199/100*c, t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith only [hc] : 1/100 ≤ 199/100*c)] at ht
    exact (min_eq_left (show shade t ≤ _ from (min_le_left _ _).trans
      (le_max_of_le_right (by linarith only [ht.2])))).trans
      (min_eq_left (by linarith only [ht.2,hu]))
  have r : (∫ t in (199/100*c)..2*c, density c t) = ∫ t in (199/100*c)..2*c, 199*c-99*t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith only [hc] : 199/100*c ≤ 2*c)] at ht
    unfold density shade
    rw [max_eq_right (by linarith only [ht.2] : c ≤ 199*c-99*t)]
    exact min_eq_right (le_min (by linarith only [ht.1]) (by linarith only [ht.1,hu]))
  have m : (∫ t in 2*c..1-c, density c t) = ∫ _t in 2*c..1-c, c := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith only [hu] : 2*c ≤ 1-c)] at ht
    unfold density
    rw [max_eq_left (by linarith only [ht.1] : 199*c-99*t ≤ c)]
    exact min_eq_right (le_min (by linarith only [ht.1,hc]) (by linarith only [ht.2]))
  have u : (∫ t in (1-c)..99/100, density c t) = ∫ t in (1-c)..99/100, 1-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith only [hc] : 1-c ≤ 99/100)] at ht
    exact (min_eq_left (show shade t ≤ _ from (min_le_right _ _).trans
      (le_max_of_le_left (by linarith only [ht.1])))).trans
      (min_eq_right (by linarith only [ht.1,hu]))
  have v := continuousDensity c
  have w : Continuous (fun t : ℝ => t) := continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (v.intervalIntegrable (1/100) (199/100*c)) (v.intervalIntegrable _ _),l,
      ← intervalIntegral.integral_add_adjacent_intervals
      (v.intervalIntegrable (199/100*c) (2*c)) (v.intervalIntegrable _ _),r,
      ← intervalIntegral.integral_add_adjacent_intervals
      (v.intervalIntegrable (2*c) (1-c)) (v.intervalIntegrable _ _),m,u,
      intervalIntegral.integral_sub intervalIntegrable_const ((w.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const (w.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul (99:ℝ) (fun t : ℝ => t)]
  simp only [intervalIntegral.integral_const,integral_id,smul_eq_mul]
  unfold mass
  ring

theorem select {K : ℝ} (hc : 1/100 ≤ c) (hu : c ≤ 1/4)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (1/100) (99/100))
    (hb : (∫ t in (1/100:ℝ)..99/100, density c t * f t) ≤ mass c * K) :
    ∃ t ∈ Icc (1/100:ℝ) (99/100), f t ≤ K := by
  have iv := hf.continuousOn_mul (continuousDensity c).continuousOn
  have iw := ((continuousDensity c).intervalIntegrable (1/100) (99/100) (μ:=volume)).mul_const K
  obtain ⟨t,ht,he⟩ := exists_le_intervalIntegral_average (by norm_num : (1/100:ℝ) < 99/100) (iv.sub iw)
  rw [intervalIntegral.integral_sub iv iw,intervalIntegral.integral_mul_const, integrate hc hu] at he
  have ht' : 0 < density c t :=
    lt_min (lt_min (lt_of_lt_of_le (by norm_num) ht.1) (by linarith only [ht.2]))
      ((lt_of_lt_of_le (by norm_num) hc).trans_le (le_max_left _ _))
  exact ⟨t,ht,(mul_le_mul_iff_right₀ ht').mp (sub_nonpos.mp (he.trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (by norm_num))))⟩

variable {d : ℕ} {X : CMatrix d}

#print axioms select
end MIPStar.Connes.Phase3Obstruction.Prism

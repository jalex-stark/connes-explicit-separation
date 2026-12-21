import Connes.Phase3Obstruction.Wide
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Vary the lower support of the threshold separately at each cut.
The integral of min(t,1-t) substitutes for the original interval length.
Its value is evaluated here on either side of 1/2.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Finset MeasureTheory
open Set (Icc)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 720000
set_option maxRecDepth 12000

noncomputable def shade (t : ℝ) := min t (1-t)
noncomputable def area (a : ℝ) :=
  if a < 1/2 then 1/4 - a^2/2 - 1/20000 else (1-a)^2/2 - 1/20000

theorem shadeContinuous : Continuous shade := by unfold shade; fun_prop

theorem shadeIntegral {a : ℝ} (ha : a < 99/100) :
    (∫ t in a..99/100, shade t) = area a := by
  have up (u : ℝ) (hu : 1/2 ≤ u) (hu' : u ≤ 99/100) :
      (∫ t in u..99/100, shade t) = (1-u)^2/2 - 1/20000 := by
    have eq : (∫ t in u..99/100, shade t) = ∫ t in u..99/100, 1-t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hu'] at ht
      exact min_eq_right (by linarith only [ht.1,hu])
    rw [eq,intervalIntegral.integral_sub intervalIntegrable_const
          ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const]
    change ((99/100:ℝ)-u) • (1:ℝ) - (∫ t in u..99/100, t) = _
    rw [integral_id,smul_eq_mul]
    ring
  unfold area
  split
  · rename_i h
    have eq : (∫ t in a..1/2, shade t) = ∫ t in a..1/2, t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le h.le] at ht
      exact min_eq_left (by linarith only [ht.2])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (shadeContinuous.intervalIntegrable a (1/2)) (shadeContinuous.intervalIntegrable _ _),eq,
      integral_id, up (1/2) le_rfl (by norm_num)]
    ring
  · rename_i h
    exact up a (le_of_not_gt h) ha.le

theorem shadeSelect {a K : ℝ} (ha : 1/100 ≤ a) (hu : a < 99/100)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a (99/100))
    (hb : (∫ t in a..99/100, shade t * f t) ≤ area a * K) :
    ∃ t ∈ Icc a (99/100), f t ≤ K := by
  have iv := hf.continuousOn_mul shadeContinuous.continuousOn
  have iw := (shadeContinuous.intervalIntegrable a (99/100) (μ:=volume)).mul_const K
  obtain ⟨t,ht,he⟩ := exists_le_intervalIntegral_average hu (iv.sub iw)
  rw [intervalIntegral.integral_sub iv iw,intervalIntegral.integral_mul_const,shadeIntegral hu] at he
  have ht' : 0 < shade t := lt_min (lt_of_lt_of_le (by norm_num) (ha.trans ht.1))
    (by linarith only [ht.2])
  exact ⟨t,ht,(mul_le_mul_iff_right₀ ht').mp (sub_nonpos.mp (he.trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (sub_nonneg.mpr hu.le))))⟩

variable {d h : ℕ} [NeZero h] {X P : CMatrix d} {r s a : ℝ}

end MIPStar.Connes.Phase3Obstruction

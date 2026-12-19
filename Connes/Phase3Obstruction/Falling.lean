import Connes.Phase3Obstruction.Window

/-!
Weighted coarea with a function bounded above by both distances to
the endpoints 0 and 1. A crossing at t has weight at most the
square root of the mismatch plus the length of the crossing.
Use AltPort's scalar spectralStep integral and the diagonal formulas
from Weighted/MatrixWindow.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Finset MeasureTheory
open Set (Icc)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

variable {x y b t c a u : ℝ} {w : ℝ → ℝ}

theorem crossWeight (hb : 0 ≤ b) (hu : b ≤ 1) (hl : c ≤ x) (hr : c ≤ 1-x) :
    c ≤ Real.sqrt (mismatch x b) := by
  rcases le_total c 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  unfold mismatch
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hl 2) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hr 2) hb]

theorem crossPoint (hb : 0 ≤ b) (hu : b ≤ 1) (hl : c ≤ t) (hr : c ≤ 1-t) :
    c * (spectralStep t y - spectralStep t x)^2 ≤
      (Real.sqrt (mismatch x b) + |y-x|) * (spectralStep t y - spectralStep t x)^2 := by
  by_cases h : spectralStep t y = spectralStep t x
  · rw [h,sub_self]; norm_num
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_iff_le_add.mp
  have k : t ≤ x+|y-x| ∧ 1-t ≤ (1-x)+|y-x| := by
    by_cases hx : t ≤ x <;> by_cases hy : t ≤ y
    · exact (h (by simp [spectralStep,hx,hy])).elim
    · constructor <;> linarith only [hx,hy,abs_nonneg (y-x),neg_le_abs (y-x)]
    · constructor <;> linarith only [hx,hy,abs_nonneg (y-x),le_abs_self (y-x)]
    · exact (h (by simp [spectralStep,hx,hy])).elim
  exact crossWeight hb hu (by linarith only [hl,k.1]) (by linarith only [hr,k.2])

theorem crossIntegral (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : b ≤ 1)
    (hw : Continuous w) (h : ∀ t ∈ Icc a u, w t ≤ t ∧ w t ≤ 1-t) (ha : a ≤ u) :
    (∫ t in a..u, w t * (c * (spectralStep t y - spectralStep t x)^2)) ≤
      c * Real.sqrt (mismatch x b) * |y-x| + c * (y-x)^2 := by
  have hi : IntervalIntegrable (fun s => c * (spectralStep s y - spectralStep s x)^2)
      volume a u := ((spectralStep_sq_sub_integrable x y).const_mul c).intervalIntegrable
  let v := Real.sqrt (mismatch x b) + |y-x|
  have hv : 0 ≤ v := by unfold v; positivity
  apply (intervalIntegral.integral_mono_on ha (hi.continuousOn_mul hw.continuousOn)
    (hi.const_mul v) ?_).trans
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (spectralStep_sq_sub_intervalIntegral_le a u x y ha) hc) hv).trans_eq
    unfold v
    ring_nf
    rw [sq_abs]
    ring
  · intro t ht
    rw [mul_left_comm,mul_left_comm v]
    exact mul_le_mul_of_nonneg_left (crossPoint hb hu (h t ht).1 (h t ht).2) hc

variable {ι : Type} [Fintype ι]

theorem fallingIntegral (c x y b : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (hw : Continuous w) (h : ∀ t ∈ Icc a u, w t ≤ t ∧ w t ≤ 1-t) (ha : a ≤ u) :
    (∫ t in a..u, w t * (∑ i, c i * (spectralStep t (y i) - spectralStep t (x i))^2)) ≤
      Real.sqrt ((∑ i, c i * mismatch (x i) (b i)) * ∑ i, c i * (y i-x i)^2) +
        ∑ i, c i * (y i-x i)^2 := by
  have hm (i : ι) : 0 ≤ mismatch (x i) (b i) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hb i).2))
      (mul_nonneg (sq_nonneg _) (hb i).1)
  simp only [mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · apply (sum_le_sum (s:=univ) fun i _ =>
      crossIntegral (x:=x i) (y:=y i) (hc i) (hb i).1 (hb i).2 hw h ha).trans
    rw [sum_add_distrib,← mul_sum]
    apply add_le_add_left
    apply Real.le_sqrt_of_sq_le
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun i _ => mul_nonneg (hc i) (hm i)
    · exact fun i _ => mul_nonneg (hc i) (sq_nonneg _)
    · intro i _
      rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt (hm i)]
      ring
  · intro i _
    exact (((spectralStep_sq_sub_integrable (x i) (y i)).const_mul (c i)).intervalIntegrable).continuousOn_mul
      hw.continuousOn

#print axioms fallingIntegral
end MIPStar.Connes.Phase3Obstruction

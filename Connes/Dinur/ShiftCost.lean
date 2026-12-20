import Connes.Dinur.CountDual
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! The scalar passage from a common vector to the failure-count inequalities.
All charges below use the unnormalized mass of passing a random subset. -/
namespace MIPStar.Connes.Dinur.Transfer
open Real CountLaw Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem relative {x : ℝ} (lo : 1 ≤ x) (hi : x ≤ 41/20) :
    x-1 ≤ 3/2 * log x := by
  have hlog : (7:ℝ)/10 ≤ log (41/20) := by
    have hx := log_le_sub_one_of_pos (show (0:ℝ) < 40/41 by norm_num)
    have id : log (41/20) + log (40/41) = log 2 := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith only [hx,id,log_two_gt_d9]
  let b := (x-1)*20/21
  have hb : 0 ≤ b := by unfold b; linarith
  have ha : 0 ≤ 1-b := by unfold b; linarith
  have e := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (41/20:ℝ) ∈ Set.Ioi 0 by norm_num)
    ha hb (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_one,
      show (1-b)*1+b*(41/20) = x by unfold b; ring] at e
  have f := mul_le_mul_of_nonneg_left hlog hb
  unfold b at e f
  linarith only [e,f]

theorem skew {p : ℝ} (lo : 0.49 ≤ p) (hi : p ≤ 1) :
    p*(1-p) ≤ 3/2*p*(-p*log p) := by
  have hp : 0 < p := by linarith
  have h := relative (show 1 ≤ p⁻¹ by rw [← one_div, le_div_iff₀ hp]; linarith)
    (show p⁻¹ ≤ 41/20 by rw [← one_div, div_le_iff₀ hp]; linarith)
  rw [log_inv] at h
  have e := mul_le_mul_of_nonneg_left h (sq_nonneg p)
  rw [mul_sub, show p^2 * p⁻¹ = p by field_simp] at e
  linarith only [e]

theorem roots {t b x z : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (√x+√(b*z))^2 ≤ (1+b/t)*x + (t+b)*z := by
  have h := sq_nonneg (√b * √x - t * √z)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hb,sq_sqrt hx,sq_sqrt hz] at h
  rw [add_sq, sq_sqrt hx, sq_sqrt (mul_nonneg hb hz), sqrt_mul hb]
  field_simp
  linarith only [h]

theorem shift {p y w m u v : ℝ} (lo : 0.49 ≤ p) (hi : p ≤ 1)
    (mn : 0 ≤ m) (up : 0 < u) (vn : 0 ≤ v)
    (cov : m*(p-y-w)^2 ≤ v*(p*(1-p))) :
    (1-u)*p*m ≤ (y+w)*m + (3/2*v/(4*u))*(-p*log p) := by
  have hp : 0 < p := by linarith
  have a := cov.trans (mul_le_mul_of_nonneg_left (skew lo hi) vn)
  have b := mul_nonneg mn (sq_nonneg (p-y-w-2*u*p))
  have h := add_nonneg b (sub_nonneg.mpr a)
  apply le_of_mul_le_mul_left _ (show 0 < 4*u*p by positivity)
  rw [mul_add, show 4*u*p * (3/2*v/(4*u)*(-p*log p)) = 3/2*v*p*(-p*log p) by field_simp]
  linarith only [h]

#print axioms relative
#print axioms skew
#print axioms roots
#print axioms shift

end
end MIPStar.Connes.Dinur.Transfer

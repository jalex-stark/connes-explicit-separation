module

public import Connes.OneMatch.Peak

@[expose] public section
/-! Scale each high mode by the square root of its capped price fraction. -/
namespace MIPStar.Connes.CapPrice
open Matrix ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

def cap (δ : ℝ) := min δ (1/32)
def factor (δ : ℝ) := Real.sqrt (cap δ / δ)

variable {δ σ : ℝ}

theorem cap_pos (h : 0 < δ) : 0 < cap δ := lt_min h (by norm_num)
theorem factor_pos (h : 0 < δ) : 0 < factor δ := Real.sqrt_pos_of_pos (div_pos (cap_pos h) h)

theorem factor_identity (h : 0 < δ) : δ * factor δ ^ 2 = cap δ := by
  rw [factor,Real.sq_sqrt (div_pos (cap_pos h) h).le,mul_div_cancel₀ _ h.ne']

theorem factor_bound (h : 0 < δ) (hh : δ < 1/2) (hs : σ ≤ 1/64) :
    factor δ ^ 2 ≤ 9/8 * ((1-δ)^2 - σ) := by
  rw [factor,Real.sq_sqrt (div_pos (cap_pos h) h).le, div_le_iff₀ h]
  rcases le_total δ (1/32) with hi|hi
  · rw [cap,min_eq_left hi]
    exact le_mul_of_one_le_left h.le (by nlinarith only [hi,hs])
  rw [cap,min_eq_right hi]
  have hz : (1/2:ℝ)^2 ≤ (1-δ)^2 := by nlinarith only [hh]
  have hk := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hz)
  nlinarith only [hk,mul_le_mul_of_nonneg_left hs h.le,hi,sq_nonneg (δ-1/32)]

variable {m : ℕ} {V : CMatrix m}

theorem scale_mass (h : 0 < δ) (V : CMatrix m) :
    δ * hsNorm (factor δ • V)^2 = cap δ * hsNorm V^2 := by
  rw [hs_scale,abs_of_pos (factor_pos h),mul_pow,← mul_assoc,factor_identity h]

theorem fourth {b : ℝ} (h : 1/2 < b) (hh : b < 1) (hs : σ ≤ 1/64)
    (hm : (b^2 - σ) * hsNorm (star V * V)^2 ≤ hsNorm V^2) :
    hsNorm (star (factor (1-b) • V) * (factor (1-b) • V))^2 ≤
    9/8 * hsNorm (factor (1-b) • V)^2 := by
  have hp := factor_pos (sub_pos.mpr hh)
  have hv := factor_bound (sub_pos.mpr hh) (by linarith only [h]) hs
  rw [sub_sub_cancel] at hv
  rw [star_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,hs_scale,hs_scale,hs_scale,
    abs_of_pos hp,mul_pow,mul_pow,mul_pow]
  have ht : factor (1-b)^2 * hsNorm (star V * V)^2 ≤ 9/8 * hsNorm V^2 := (mul_le_mul_of_nonneg_right hv (sq_nonneg (hsNorm (star V * V)))).trans
    (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 9/8)))
  rw [mul_left_comm (9/8:ℝ)]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

end
end MIPStar.Connes.CapPrice

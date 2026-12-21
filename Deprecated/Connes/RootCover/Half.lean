import Connes.RootCover.Half

/-! Declarations formerly in `Connes.RootCover.Half` that no main theorem uses. -/

/-!
# A one-sided trace estimate at half coverage

Compare half the original effect to the new projection. The missing
trace is then quadratic in the lost square-root columns. A full unit
of coverage would require the stronger control of cross terms.
-/
namespace MIPStar.Connes.RootCover
open MIPStar.Connes.MatrixSupport

open AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} {D U E : CMatrix d}

open Refine (cap cap_pos)
variable {P F : CMatrix d} {s : ℝ}

theorem bias (hd : 0 ≤ D) (hs : 0 ≤ s) :
    D*D ≤ (9:ℝ) • (cap D s * cap D s) + (9/8*s^2:ℝ) • matrixRealSupport D := by
  have h (x : ℝ) (hx : x ∈ spectrum ℝ D) :
      x*x ≤ 9*(max (x-s) 0 * max (x-s) 0) + 9/8*s^2*(if x = 0 then 0 else 1) := by
    by_cases hz : x = 0
    · simp [hz,hs]
    rw [if_neg hz,mul_one]
    rcases le_total (x-s) 0 with h|h
    · rw [max_eq_right h]
      have he := pow_le_pow_left₀ (spectrum_nonneg_of_nonneg hd hx) (sub_nonpos.mp h) 2
      linarith only [he,sq_nonneg s]
    · rw [max_eq_left h]
      linarith only [sq_nonneg (8*x-9*s)]
  have he := cfc_mono (a:=D) h (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)
  rw [cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ D hd.isSelfAdjoint,
    cfc_add D _ _ (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)] at he
  exact he

theorem missed (hd : 0 ≤ D) (hs : 0 ≤ s) (hp : IsStarProjection P)
    (hf : IsStarProjection F) (hr : D.rank ≤ F.rank) :
    (normalizedTrace (D*(1-P))).re ≤ 9 * hsNorm ((1-P)*cap (CFC.sqrt D) s)^2 +
      (9/8*s^2) * (normalizedTrace F).re := by
  let X := CFC.sqrt D
  have hx : 0 ≤ X := CFC.sqrt_nonneg _
  have hk : X.rank ≤ F.rank := by
    rw [show X = _ from matrix_sqrt_eq_cfc_real hd]
    exact (matrix_cfc_rank_le hd.isSelfAdjoint.isHermitian _ Real.sqrt_zero).trans hr
  have ht := matrixProjection_rank_trace_mono (matrixRealSupport_isStarProjection X) hf
    ((matrix_cfc_rank_le hx.isSelfAdjoint.isHermitian _ (by norm_num)).trans hk)
  have hl := normalizedTrace_mul_re_mono (matrixRealSupport_isStarProjection X).nonneg
    hp.one_sub.le_one
  rw [mul_one,normalizedTrace_mul_comm] at hl
  have he := normalizedTrace_mul_re_mono hp.one_sub.nonneg (bias hx hs)
  rw [show X*X = D from CFC.sqrt_mul_sqrt_self D hd,mul_add,mul_smul_comm,mul_smul_comm,
    normalizedTrace_add,Complex.add_re,normalizedTrace_real_smul,normalizedTrace_real_smul,
    normalizedTrace_mul_comm (1-P) D] at he
  have hg := congrArg Complex.re (normalizedTrace_gram ((1-P)*cap X s))
  rw [Complex.ofReal_re,star_mul,(cap_pos _ _).isSelfAdjoint.star_eq,
    hp.one_sub.isSelfAdjoint.star_eq,←mul_assoc,mul_assoc _ (1-P) (1-P),
    hp.one_sub.isIdempotentElem.eq,normalizedTrace_mul_comm (cap X s * (1-P)) (cap X s),
    ←mul_assoc,normalizedTrace_mul_comm] at hg
  rw [hg] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hl.trans ht) (by positivity)))

end
end MIPStar.Connes.RootCover

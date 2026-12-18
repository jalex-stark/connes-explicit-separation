module

public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.RootCover.Variance
public import Connes.SmoothCover.Mass

@[expose] public section
/-!
# Sandwich a rounded test by the original two cuts

A trace comparison against a projection costs at most the smoothing
error in normalized Hilbert–Schmidt norm. Only the rounded test,
rather than the initial test function, pays the coarea loss.
-/
namespace MIPStar.Connes.Aperture

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {S X Y Z : CMatrix d} {β γ η : ℝ}

theorem order_norm (hx : 0 ≤ X) (hl : X ≤ 1) : matrixOpNorm X ≤ 1 := by
  change ‖X‖ ≤ 1
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg X hx).mpr hl

variable [NeZero d]

theorem pair_le (hz : IsStarProjection Z) (X : CMatrix d) :
    (normalizedTrace (Z*X)).re ≤ hsNorm X := by
  have hm : hsNorm Z ≤ 1 := (hsNorm_le_matrixOpNorm Z).trans
    (order_norm hz.nonneg hz.le_one)
  have ht := (le_abs_self _).trans (abs_normalizedTrace_pairing_re_le Z X)
  rw [hz.isSelfAdjoint.star_eq] at ht
  exact ht.trans (mul_le_of_le_one_left (hsNorm_nonneg X) hm)

theorem compare_lower {t : ℝ} (hz : IsStarProjection Z) (hx : Z ≤ X)
    (hy : 0 ≤ Y) (hy1 : Y ≤ 1) (ht : t ≤ 3/4) :
    (normalizedTrace Z).re ≤ (normalizedTrace (matrixSpectralCut Y t)).re +
      4*hsNorm (X-Y) := by
  have hp := matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian t
  have h := normalizedTrace_mul_re_mono hz.nonneg
    (Refine.missed hy hy1 (show t ≤ 1-1/4 by linarith only [ht]))
  rw [mul_smul_comm,normalizedTrace_real_smul,mul_sub,mul_sub,mul_one,
    normalizedTrace_sub,normalizedTrace_sub,Complex.sub_re,Complex.sub_re] at h
  have ha := normalizedTrace_mul_re_mono hz.nonneg hx
  rw [hz.isIdempotentElem.eq] at ha
  have hb := normalizedTrace_mul_re_mono hp.nonneg hz.le_one
  rw [mul_one,normalizedTrace_mul_comm] at hb
  have hc := pair_le hz (X-Y)
  rw [mul_sub,normalizedTrace_sub,Complex.sub_re] at hc
  linarith only [h,ha,hb,hc]

theorem compare_upper {t : ℝ} (hz : IsStarProjection Z) (hx : X ≤ Z)
    (hy : 0 ≤ Y) (ht : 1/4 ≤ t) :
    (normalizedTrace ((1-Z)*matrixSpectralCut Y t)).re ≤ 4*hsNorm (X-Y) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hh : t⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ ht0 (by norm_num)]
    norm_num
    linarith only [ht]
  have he := (matrixSpectralCut_le_scaled hy ht0).trans (smul_le_smul_of_nonneg_right hh hy)
  have h := normalizedTrace_mul_re_mono hz.one_sub.nonneg he
  rw [mul_smul_comm,normalizedTrace_real_smul] at h
  have ha := normalizedTrace_mul_re_mono hz.one_sub.nonneg hx
  rw [sub_mul (1:CMatrix d) Z Z,one_mul,hz.isIdempotentElem.eq,sub_self] at ha
  simp only [normalizedTrace, Matrix.trace_zero, zero_div, Complex.zero_re] at ha
  have hc := pair_le hz.one_sub (Y-X)
  rw [mul_sub,normalizedTrace_sub,Complex.sub_re,hsNorm_sub_comm] at hc
  unfold normalizedTrace at hc h ⊢
  linarith only [h,ha,hc]

end
end MIPStar.Connes.Aperture

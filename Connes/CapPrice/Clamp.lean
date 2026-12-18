import Connes.MatrixSupport.Clamp
import Connes.TerminalWindow
import Connes.Refine.Recover
import Connes.GyzInterface

/-!
# A trace lower bound after singular-value clipping

For a nonnegative scalar t one has
27 t² − 4 t⁴ ≤ 27 t min(t,1). Applied to the singular values
this gives an explicit lower bound against a contraction that
also enjoys the energy monotonicity of the GYZ clipping lemma.
-/
namespace MIPStar.Connes.CapPrice
open MIPStar.Connes.MatrixSupport

open Matrix AltPort Crown Finset
open Terminal (Window)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ}

theorem point {t : ℝ} (_ht : 0 ≤ t) :
    27*t^2 - 4*t^4 ≤ 27*(t*min t 1) := by
  rcases le_total t 1 with h|h
  · rw [min_eq_left h]
    linarith only [sq_nonneg t,sq_nonneg (t^2)]
  rw [min_eq_right h]
  linarith only [show 0 ≤ t*(2*t-3)^2*(t+3) by positivity]

theorem clamp_cfc {A : CMatrix m} (ha : 0 ≤ A) :
    (27:ℝ) • A^2 - (4:ℝ) • A^4 ≤ (27:ℝ) • (A * cfc (fun t : ℝ => min t 1) A) := by
  have t : cfc (fun x : ℝ => 27*x^2 - 4*x^4) A ≤
      cfc (fun x : ℝ => 27*(x*min x 1)) A := by
    apply (cfc_le_iff _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _) ha.isSelfAdjoint).mpr
    intro x hx
    exact point (spectrum_nonneg_of_nonneg ha hx)
  rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
    cfc_pow_id (R:=ℝ) A 2 ha.isSelfAdjoint,cfc_pow_id (R:=ℝ) A 4 ha.isSelfAdjoint,
    cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),cfc_id' ℝ A ha.isSelfAdjoint] at t
  exact t

theorem clamp_pair (X : CMatrix m) :
    27*hsNorm X^2 - 4*hsNorm (star X * X)^2 ≤ 27*(metric m).dot X (matrixRectClamp X) := by
  let A := matrixRectAbs X
  have hg : A^2 = star X * X := by rw [pow_two]; exact matrixRectAbs_mul_self X
  have hq : A^4 = star (star X * X) * (star X * X) := by
    rw [← hg,(matrixRectAbs_nonneg X).isSelfAdjoint.pow 2 |>.star_eq,←pow_two,←pow_mul]
  have ht : A * cfc (fun t : ℝ => min t 1) A = star X * matrixRectClamp X := by
    rw [matrixRectClamp,← Matrix.mul_assoc,← hg,pow_two,Matrix.mul_assoc,
      matrixRectAbs_mul_clampMultiplier]
  have h := normalizedTrace_re_mono (clamp_cfc (matrixRectAbs_nonneg X))
  rw [normalizedTrace_sub,Complex.sub_re,normalizedTrace_real_smul,normalizedTrace_real_smul,
    normalizedTrace_real_smul,hg,hq,ht,normalizedTrace_gram,normalizedTrace_gram,Complex.ofReal_re,Complex.ofReal_re] at h
  rw [metric_complex]
  exact h

end
end MIPStar.Connes.CapPrice

import Connes.MatrixSupport.Spectral
import Connes.Refine.Cap
import Connes.GyzInterface

/-!
# Two successive thresholds

Apply the channel estimate to a softly thresholded square root,
at half of the target level. Its energy does not increase, and
the sum of the inputs admits an operator bound. A second soft
threshold recovers the desired support exactly.
-/
namespace MIPStar.Connes.RootCover
open MIPStar.Connes.MatrixSupport

open AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} {D U E : CMatrix d}

open Refine (cap cap_pos)
variable {s : ℝ}

theorem root_cut (hd : 0 ≤ D) (hs : 0 ≤ s) :
    matrixSpectralCut (CFC.sqrt D) s = matrixSpectralCut D (s^2) := by
  rw [matrixSpectralCut, matrix_sqrt_eq_cfc_real hd,
    ← cfc_comp' (spectralStep s) Real.sqrt D
      ((D.finite_real_spectrum.image Real.sqrt).continuousOn _)
      (D.finite_real_spectrum.continuousOn _) hd.isSelfAdjoint, matrixSpectralCut]
  apply cfc_congr
  intro t ht
  simp only [spectralStep,Real.le_sqrt hs (spectrum_nonneg_of_nonneg hd ht)]

theorem cap_cut (hd : 0 ≤ D) (hs : 0 < s) :
    matrixSpectralCut (cap D (s/2)) (s/2) = matrixSpectralCut D s := by
  let f := fun x : ℝ => max (x-s/2) 0
  rw [matrixSpectralCut,cap,←cfc_comp' (spectralStep (s/2)) f D
      ((D.finite_real_spectrum.image f).continuousOn _)
      (D.finite_real_spectrum.continuousOn _) hd.isSelfAdjoint,matrixSpectralCut]
  apply cfc_congr
  intro t _
  have he : s/2 ≤ f t ↔ s ≤ t := by
    rw [show f t = _ from rfl,le_max_iff]
    constructor
    · rintro (h|h) <;> linarith
    · exact fun h => Or.inl (by linarith)
  simp only [spectralStep,he]

theorem cap_cap (hd : 0 ≤ D) (hs : 0 ≤ s) :
    cap (cap D (s/2)) (s/2) = cap D s := by
  let f := fun x : ℝ => max (x-s/2) 0
  rw [cap,cap,←cfc_comp' f f D
      ((D.finite_real_spectrum.image f).continuousOn _)
      (D.finite_real_spectrum.continuousOn _) hd.isSelfAdjoint,cap]
  apply cfc_congr
  intro t _
  dsimp only [f]
  rcases le_total (t-s/2) 0 with h|h
  · rw [max_eq_right h,max_eq_right (by linarith : 0-s/2 ≤ 0),
      max_eq_right (by linarith : t-s ≤ 0)]
  · rw [max_eq_left h,show t-s/2-s/2=t-s by ring]

theorem cap_bound (hd : 0 ≤ D) (hs : 0 < s) :
    cap D (s/2) ≤ (2*s)⁻¹ • (D*D) := by
  have h (x : ℝ) (_ : x ∈ spectrum ℝ D) : max (x-s/2) 0 ≤ (2*s)⁻¹*(x*x) := by
    apply max_le
    · rw [← div_eq_inv_mul]
      apply (le_div_iff₀ (by positivity : 0 < 2*s)).mpr
      linarith only [sq_nonneg (x-s)]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have he := cfc_mono (a:=D) h (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)
  rw [cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ D hd.isSelfAdjoint] at he
  exact he

theorem cap_energy {h : ℕ} (V : Fin h → UnitaryMatrix d) (hd : 0 ≤ D) (s : ℝ) :
    matrixCoordinateEnergy V (cap D s) ≤ matrixCoordinateEnergy V D := by
  have hl (x y : ℝ) : |max (x-s) 0 - max (y-s) 0| ≤ 1 * |x-y| := by
    rw [one_mul,abs_le]
    rcases le_total (x-s) 0 with hx|hx <;> rcases le_total (y-s) 0 with hy|hy
    all_goals
      first | rw [max_eq_left hx] | rw [max_eq_right hx]
      first | rw [max_eq_left hy] | rw [max_eq_right hy]
      constructor <;> linarith only [le_abs_self (x-y),neg_le_abs (x-y),hx,hy]
  simpa only [one_pow,one_mul] using matrixCoordinateEnergy_cfc_le V
    hd.isSelfAdjoint.isHermitian (fun x => max (x-s) 0) (le_of_lt zero_lt_one) hl

end
end MIPStar.Connes.RootCover

import Connes.MatrixSupport.Clamp
import Connes.TerminalWindow
import Connes.Refine.Recover
import Connes.GyzInterface
import Connes.Refine.Scaled

/-! Control the generator energy of a clipped eigenvector directly. -/
namespace MIPStar.Connes.OneMatch
open MIPStar.Connes.MatrixSupport

open Matrix AltPort Crown Finset
open Terminal (Window)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ}

theorem clip_op (X : CMatrix m) : matrixOpNorm (matrixRectClamp X) ≤ 1 := by
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (star_mul_self_nonneg (matrixRectClamp X))).mpr (matrixRectClamp_gram_le_one X)
  rw [CStarRing.norm_star_mul_self] at h
  change matrixOpNorm (matrixRectClamp X) * matrixOpNorm (matrixRectClamp X) ≤ 1 at h
  nlinarith only [h,sq_nonneg (matrixOpNorm (matrixRectClamp X)-1)]

theorem clip_left (hl : A * X = X) : A * matrixRectClamp X = matrixRectClamp X := by
  rw [matrixRectClamp,← Matrix.mul_assoc,hl]

theorem clip_right (hr : X * B = X) : matrixRectClamp X * B = matrixRectClamp X := by
  have h : Bᴴ * Xᴴ = Xᴴ := by simpa using congrArg Matrix.conjTranspose hr
  have hh := clip_left h
  rw [matrixRectClamp_conjTranspose] at hh
  simpa using congrArg Matrix.conjTranspose hh

theorem clip_energy (W : Fin h → UnitaryMatrix m) (X : CMatrix m) :
    matrixCoordinateEnergy W (matrixRectClamp X) ≤ matrixCoordinateEnergy W X :=
  matrixIntertwiningEnergy_clamp_le m W W X

variable [NeZero m] [NeZero h]

theorem eigen_energy (he : heat W n V = b • V) (hb : 1/2 < b) :
    (n:ℝ) * matrixCoordinateEnergy W V ≤ 4*((1-b)*hsNorm V^2) := by
  have k := (Lines.form_bounds W n V).1
  have p : 0 < b := by linarith only [hb]
  rw [he,Refine.energy_scale _ p,(metric m).sub',(metric m).scale',metric_self] at k
  have hq := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ 4*b^2 by nlinarith only [hb])
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (matrixCoordinateEnergy_nonneg W V))
  linarith only [hq,k]

theorem clipped_energy (he : heat W n V = b • V) (hb : 1/2 < b) :
    (n:ℝ) * matrixCoordinateEnergy W (matrixRectClamp V) ≤ 4*((1-b)*hsNorm V^2) :=
  (mul_le_mul_of_nonneg_left (clip_energy _ _) (Nat.cast_nonneg _)).trans (eigen_energy he hb)

end
end MIPStar.Connes.OneMatch

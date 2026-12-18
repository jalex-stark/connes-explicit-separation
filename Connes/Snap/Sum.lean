import Connes.MatrixSupport.Rectangles
import Connes.ShortBand.Global

/-! The short-energy form is additive across supported rectangles. -/
namespace MIPStar.Connes.Snap
open MIPStar.Connes.MatrixSupport
open AltPort ShortBand Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

theorem twice (F : CMatrix m →ₗ[ℂ] CMatrix m) (X : CMatrix m) :
    2*matrixChannelEnergy F X = hsNorm X^2 - hsNorm (F X)^2 + hsNorm (X-F X)^2 := by
  rw [hsNorm_sub_sq,matrixChannelEnergy]
  ring

theorem scale (F : CMatrix m →ₗ[ℂ] CMatrix m) (X : CMatrix m) (z : ℂ) :
    matrixChannelEnergy F (z • X) = ‖z‖^2 * matrixChannelEnergy F X := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [twice,mul_left_comm 2,twice,map_smul,←smul_sub,hsNorm_smul,hsNorm_smul,hsNorm_smul]
  ring

variable (t : Data m I)
abbrev short := t.t.F.toLinearMap

theorem sum_energy (X : t.S → t.S → CMatrix m)
    (h : ∀ i j, X i j ∈ matrixRectangleSubmodule (t.block i) (t.block j)) :
    matrixChannelEnergy (short t) (∑ i, ∑ j, X i j) =
      ∑ i, ∑ j, matrixChannelEnergy (short t) (X i j) := by
  let Y i j := short t (X i j)
  have hk (i j) : Y i j ∈ matrixRectangleSubmodule (t.block i) (t.block j) :=
    t.t.invariant i.val j.val _ (h i j)
  have hu (i j) : X i j - Y i j ∈ matrixRectangleSubmodule (t.block i) (t.block j) :=
    Submodule.sub_mem _ (h i j) (hk i j)
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [twice]
  simp only [map_sum,← sum_sub_distrib,Finset.mul_sum,twice]
  change hsNorm (∑ i, ∑ j, X i j)^2 - hsNorm (∑ i, ∑ j, Y i j)^2 +
    hsNorm (∑ i, ∑ j, (X i j - Y i j))^2 = _
  rw [matrixRectangles_sum_hsNorm_sq t.block t.block X t.proj t.proj t.orth t.orth
    (fun i j => (h i j).1) (fun i j => (h i j).2),
    matrixRectangles_sum_hsNorm_sq t.block t.block Y t.proj t.proj t.orth t.orth
    (fun i j => (hk i j).1) (fun i j => (hk i j).2),
    matrixRectangles_sum_hsNorm_sq t.block t.block (fun i j => X i j-Y i j)
      t.proj t.proj t.orth t.orth (fun i j => (hu i j).1) (fun i j => (hu i j).2)]
  simp only [Y,sum_add_distrib,sum_sub_distrib]

theorem corner (X : CMatrix m) :
    matrixChannelEnergy (short t) (t.sub*X*t.sub) ≤ matrixChannelEnergy (short t) X := by
  let p := t.sub
  have hp := t.sub_proj
  have h : t.sub ∈ matrixPartitionScalarAlgebra t.E :=
    (matrixPartitionScalarAlgebra t.E).sum_mem (fun i _ =>
      matrixPartitionScalarAlgebra_projection_mem t.E i.val)
  have ck : short t (p*X*p) = p*short t X*p := t.t.module_map _ _ _ h h
  have dec (Z : CMatrix m) : hsNorm Z^2 =
      hsNorm (Z-p*Z*p)^2 + hsNorm (p*Z*p)^2 := by
    simpa only [sub_zero] using Data.Anchor.pythagoras p Z 0 hp (mul_zero _) (zero_mul _)
  have hk := pow_le_pow_left₀ (hsNorm_nonneg _)
    (matrixUCP_hsNorm_le t.t.F t.t.one t.t.trace (X-p*X*p)) 2
  change hsNorm (short t (X-p*X*p))^2 ≤ _ at hk
  rw [map_sub,ck] at hk
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  change 2 * matrixChannelEnergy (short t) (p*X*p) ≤ _
  rw [twice,twice,ck,← sub_mul,← mul_sub]
  linarith only [dec X,dec (short t X),dec (X-short t X),hk,
    sq_nonneg (hsNorm ((X-short t X)-p*(X-short t X)*p))]

end
end MIPStar.Connes.Snap

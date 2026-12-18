import Connes.MatrixSupport.Rectangles
import Connes.ShortPole.Distinct
import Connes.GyzInterface
import Connes.ShortLine.Residual

/-!
# Joint rectangular estimate

Use the orthonormal eigenbasis construction of Gao–Yu–Zhi
Analysis/MatrixALTHighSpectralBounds (714041680d5a7125d0f475d63241e433fce65713)
on the short power. All its vectors are also eigenvectors of the long
power. The long approximation uses the short classification.
-/
namespace MIPStar.Connes.ShortLine
open MIPStar.Connes.MatrixSupport
open AltPort ShortPole
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

structure Sweep (t : Frame m I) where
  L : CMatrix m →CP CMatrix m
  one : L 1 = 1
  trace : ∀ Y, normalizedTrace (L Y) = normalizedTrace Y
  pair : ∀ X Y, normalizedTrace (star (L X) * Y) = normalizedTrace (star X * L Y)
  module_map : ∀ A X B, A ∈ matrixPartitionScalarAlgebra t.E → B ∈ matrixPartitionScalarAlgebra t.E →
    L (A * X * B) = A * L X * B
  power : ∀ (X : CMatrix m) (b : ℝ), t.F X = (b:ℂ) • X → L X = ((b^128:ℝ):ℂ) • X

variable {t : Frame m I} (s : Sweep t) {i j : I} {a r : ℝ} {W : CMatrix m}

theorem Sweep.invariant (i j : I) :
    ∀ X ∈ matrixRectangleSubmodule (t.E i) (t.E j),
      s.L.toLinearMap X ∈ matrixRectangleSubmodule (t.E i) (t.E j) :=
  matrixBimodule_rectangle_invariant (matrixPartitionScalarAlgebra t.E) s.L.toLinearMap
    s.module_map _ _ (matrixPartitionScalarAlgebra_projection_mem t.E i)
    (matrixPartitionScalarAlgebra_projection_mem t.E j)

theorem large (h : High t i j) :
    ¬ ‖matrixRectangleHilbertMap t.F.toLinearMap (t.E i) (t.E j) (t.invariant i j)‖ ≤ 1/2 := by
  intro hn
  obtain ⟨b,X,hx,hl,hr,he,hh⟩ := h
  have hd := matrixRectangleHilbertMap_bound _ _ _ _ _ hn X hl hr
  rw [he,hsNorm_smul,Complex.norm_real,Real.norm_eq_abs] at hd
  have hp := lt_of_le_of_ne (hsNorm_nonneg X) (Ne.symm ((hsNorm_eq_zero_iff X).not.mpr hx))
  linarith only [hh,(mul_le_mul_iff_left₀ hp).mp hd,le_abs_self b]

end
end MIPStar.Connes.ShortLine

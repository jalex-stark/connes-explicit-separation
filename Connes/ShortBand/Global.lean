import Connes.MatrixSupport.Units
import Connes.MatrixSupport.Rectangles
import Connes.Bands.Products
import Connes.ShortBand.Entries

/-!
# Uniform approximation by the compressed matrix entries

The orthogonal projection onto the span is an auxiliary Hilbert
space map. Its image need not be a subalgebra. The coefficients
obey the same vertex estimate as the input.
-/
namespace MIPStar.Connes.ShortBand.Data.Anchor
open MIPStar.Connes.MatrixSupport

open AltPort Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor) {X : CMatrix m}

abbrev project := matrixSubmoduleTraceProjection (matrixUnitSpan a.entry)

theorem boxes (X : CMatrix m) : t.sub * X * t.sub = ∑ i, ∑ j, t.box X i j :=
  (matrixRectangles_sum_compression t.block t.block X).symm

theorem compress (X : CMatrix m) : a.project (t.sub * X * t.sub) = a.project X :=
  matrixUnitSpan_projection_compression t.block a.entry t.proj t.orth a.support X

theorem restricted (X : CMatrix m) (i j : t.S) :
    a.project (t.box X i j) =
      matrixSubmoduleTraceProjection (ℂ ∙ a.entry i j) (t.box X i j) :=
  matrixUnitSpan_projection_rectangle t.block a.entry t.proj t.orth a.support i j _
    (t.left X i j) (t.right X i j)

theorem pieces (hx : matrixOpNorm X ≤ 1) :
    ∃ z : t.S → t.S → ℂ, a.project X = ∑ i, ∑ j, z i j • a.entry i j ∧
      (∑ i, ∑ j, (t.rad i + t.rad j)*hsNorm (z i j • a.entry i j)^2) ≤ 2*t.retained := by
  have h (i j : t.S) : ∃ z : ℂ, z • a.entry i j = a.project (t.box X i j) := by
    rw [a.restricted X i j]
    exact Submodule.mem_span_singleton.mp (matrixSubmoduleTraceProjection_mem _ _)
  choose z hz using h
  refine ⟨z,?_,?_⟩
  · rw [← a.compress X,boxes]
    simp only [map_sum,hz]
  refine le_trans ?_ (t.weighted_sum hx)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [hz]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsNorm_nonneg _)
    (matrixSubmoduleTraceProjection_hsNorm_le _ _) 2)
    (add_nonneg (t.rad_pos i).le (t.rad_pos j).le)

theorem compress_exact (X : CMatrix m) : t.F (t.sub*X*t.sub) = t.sub*t.F X*t.sub := by
  have h : t.sub ∈ matrixPartitionScalarAlgebra t.E :=
    (matrixPartitionScalarAlgebra t.E).sum_mem (fun i _ =>
      matrixPartitionScalarAlgebra_projection_mem t.E i.val)
  exact t.s.module_map _ X _ h h

theorem pythagoras (P X Y : CMatrix m) (hp : IsStarProjection P) (hl : P*Y = Y) (hr : Y*P = Y) :
    hsNorm (X-Y)^2 = hsNorm (X-P*X*P)^2 + hsNorm (P*X*P-Y)^2 := by
  have hh := hp.isIdempotentElem.eq
  have hm := matrixRectangle_pairing_compress_left P P Y X hp hp hl hr
  have hn := matrixRectangle_pairing_compress_left P P (P*X*P) X hp hp
    (by rw [← mul_assoc,← mul_assoc,hh]) (by rw [mul_assoc,hh])
  rw [hsNorm_sub_sq,hsNorm_sub_sq,hsNorm_sub_sq,hm,←hn,normalizedTrace_gram,Complex.ofReal_re]
  ring

end
end MIPStar.Connes.ShortBand.Data.Anchor

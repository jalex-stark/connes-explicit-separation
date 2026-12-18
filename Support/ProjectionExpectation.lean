module

public import Support.ProjectionOrder
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Trace-preserving expectation onto a matrix subalgebra -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {d : ℕ} [NeZero d] (S : StarSubalgebra ℂ (CMatrix d))

/-- The subalgebra, viewed in Hilbert–Schmidt geometry. -/
def matrixTraceSubmodule : Submodule ℂ (FiniteMatrixHilbert d) :=
  S.toSubalgebra.toSubmodule.comap (finiteMatrixHilbertEquiv d).symm.toLinearMap

noncomputable def matrixTraceProjection : CMatrix d →ₗ[ℂ] CMatrix d :=
  (finiteMatrixHilbertEquiv d).symm.toLinearMap.comp
    ((matrixTraceSubmodule S).starProjection.toLinearMap.comp (finiteMatrixHilbertEquiv d).toLinearMap)

theorem matrixTraceProjection_embedding (X : CMatrix d) :
    finiteMatrixHilbertEquiv d (matrixTraceProjection S X) =
      (matrixTraceSubmodule S).starProjection (finiteMatrixHilbertEquiv d X) := rfl

theorem matrixTraceProjection_mem (X : CMatrix d) : matrixTraceProjection S X ∈ S :=
  (matrixTraceSubmodule S).starProjection_apply_mem (finiteMatrixHilbertEquiv d X)

theorem matrixTraceProjection_eq_self (X : CMatrix d) (hX : X ∈ S) :
    matrixTraceProjection S X = X := by
  apply (finiteMatrixHilbertEquiv d).injective
  rw [matrixTraceProjection_embedding, Submodule.starProjection_eq_self_iff]
  exact hX

theorem matrixTraceProjection_hsNorm_le (X : CMatrix d) :
    hsNorm (matrixTraceProjection S X) ≤ hsNorm X := by
  rw [← finiteMatrixHilbert_norm d, ← finiteMatrixHilbert_norm d, matrixTraceProjection_embedding]
  exact Submodule.norm_starProjection_apply_le _ _

theorem matrixTraceProjection_orthogonal (X B : CMatrix d) (hB : B ∈ S) :
    normalizedTrace (star B * (X - matrixTraceProjection S X)) = 0 := by
  rw [← finiteMatrixHilbert_inner d, map_sub, matrixTraceProjection_embedding]
  exact (matrixTraceSubmodule S).sub_starProjection_mem_orthogonal _ _ hB

theorem matrixTraceProjection_unique (X Z : CMatrix d) (hZ : Z ∈ S)
    (horth : ∀ B ∈ S, normalizedTrace (star B * (X - Z)) = 0) :
    matrixTraceProjection S X = Z := by
  apply (finiteMatrixHilbertEquiv d).injective
  rw [matrixTraceProjection_embedding]
  refine (matrixTraceSubmodule S).eq_starProjection_of_mem_orthogonal hZ ?_
  intro w hw
  exact horth ((finiteMatrixHilbertEquiv d).symm w) hw

theorem matrixTraceProjection_star (X : CMatrix d) :
    matrixTraceProjection S (star X) = star (matrixTraceProjection S X) := by
  apply matrixTraceProjection_unique S _ _ (star_mem (matrixTraceProjection_mem S X))
  intro B hB
  have h := matrixTraceProjection_orthogonal S X (star B) (star_mem hB)
  rw [star_star, normalizedTrace_mul_comm] at h
  simpa only [star_zero, ← normalizedTrace_star, star_mul, star_sub] using congrArg star h

open scoped Matrix.Norms.L2Operator CStarAlgebra

/-- Testing against the negative part of the image proves positivity. -/
theorem matrixTraceProjection_nonneg {X : CMatrix d} (hX : 0 ≤ X) :
    0 ≤ matrixTraceProjection S X := by
  letI : CStarAlgebra (CMatrix d) := {}
  letI : IsClosed (S : Set (CMatrix d)) := S.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  let Y := matrixTraceProjection S X
  have hy : IsSelfAdjoint Y := by
    change star (matrixTraceProjection S X) = _
    rw [← matrixTraceProjection_star, hX.isSelfAdjoint.star_eq]
  have hm : Y⁻ ∈ S := negPart_mem_closed (matrixTraceProjection_mem S X) hy
  have hn := CFC.negPart_nonneg Y
  have ht := matrixTraceProjection_orthogonal S X Y⁻ hm
  rw [hn.isSelfAdjoint.star_eq, mul_sub, normalizedTrace_sub, sub_eq_zero] at ht
  have hb : 0 ≤ normalizedTrace (Y⁻ * Y) := ht ▸ normalizedTrace_mul_nonneg _ _ hn hX
  have hzero : Y⁻ * Y + star (Y⁻) * Y⁻ = 0 := by
    rw [hn.isSelfAdjoint.star_eq, ← mul_add, ← eq_add_of_sub_eq (CFC.posPart_sub_negPart Y hy),
      CFC.negPart_mul_posPart]
  have hc := congrArg normalizedTrace hzero
  rw [normalizedTrace_add, normalizedTrace_zero, normalizedTrace_gram] at hc
  have hs : hsNorm Y⁻ ^ 2 = 0 := by
    have := congrArg Complex.re hc
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    have hnonneg : 0 ≤ (normalizedTrace (Y⁻ * Y)).re := (Complex.le_def.mp hb).1
    exact le_antisymm ((le_add_of_nonneg_left hnonneg).trans_eq this) (sq_nonneg _)
  exact (CFC.negPart_eq_zero_iff Y hy).mp ((hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hs))

/-- The orthogonality equations give the left module law immediately. -/
theorem matrixTraceProjection_mul_left {B : CMatrix d} (hB : B ∈ S) (X : CMatrix d) :
    matrixTraceProjection S (B * X) = B * matrixTraceProjection S X := by
  refine matrixTraceProjection_unique S _ _ (mul_mem hB (matrixTraceProjection_mem S X)) ?_
  intro D hD
  rw [← mul_sub, ← mul_assoc]
  simpa only [star_mul, star_star] using
    matrixTraceProjection_orthogonal S X (star B * D) (mul_mem (star_mem hB) hD)

/-- Kadison's inequality is positivity of the squared residual. -/
theorem matrixTraceProjection_gram_le (X : CMatrix d) :
    star (matrixTraceProjection S X) * matrixTraceProjection S X ≤
      matrixTraceProjection S (star X * X) := by
  let Y := matrixTraceProjection S X
  have hm : Y ∈ S := matrixTraceProjection_mem S X
  have h1 : matrixTraceProjection S (star Y * X) = star Y * Y :=
    matrixTraceProjection_mul_left S (star_mem hm) X
  have h2 : matrixTraceProjection S (star X * Y) = star Y * Y := by
    simpa only [← matrixTraceProjection_star, star_mul, star_star] using congrArg star h1
  have h3 := matrixTraceProjection_eq_self S (star Y * Y) (mul_mem (star_mem hm) hm)
  have h := matrixTraceProjection_nonneg S (star_mul_self_nonneg (X - Y))
  rw [star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, h1, h2, h3,
    sub_self, sub_zero] at h
  exact sub_nonneg.mp h

/-- Order preservation and the Gram estimate give operator-norm contractivity. -/

theorem matrixTraceProjection_matrixOpNorm_le (X : CMatrix d) :
    matrixOpNorm (matrixTraceProjection S X) ≤ matrixOpNorm X := by
  letI : CStarAlgebra (CMatrix d) := {}
  change ‖matrixTraceProjection S X‖ ≤ ‖X‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, ← CStarRing.norm_star_mul_self]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg _)).mpr
  apply (matrixTraceProjection_gram_le S X).trans
  let K := algebraMap ℝ (CMatrix d) (‖X‖ ^ 2)
  have hk : K ∈ S := by
    rw [show K = (‖X‖ ^ 2) • (1 : CMatrix d) from Algebra.algebraMap_eq_smul_one _,
      ← Complex.coe_smul]
    exact S.toSubalgebra.toSubmodule.smul_mem _ (one_mem S)
  have hb : star X * X ≤ K := CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have h := matrixTraceProjection_nonneg S (sub_nonneg.mpr hb)
  rw [map_sub, matrixTraceProjection_eq_self S K hk] at h
  exact sub_nonneg.mp h

end MIPStar.Connes.MatrixKit

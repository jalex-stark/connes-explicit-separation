module

public import Connes.GyzInterface
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.RCLike.Extend

/-!
# Positive real functionals on finite matrices

The pairing and negative-part argument adapt TraceDual.Final, using
Gao–Yu–Zhi's MatrixConditionalExpectation technique from ThomGame Analysis
revision 714041680d5a7125d0f475d63241e433fce65713.
-/

@[expose] public section
namespace MIPStar.Connes.Charge

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m : ℕ} [NeZero m]

theorem density (f : CMatrix m →ₗ[ℝ] ℝ) :
    ∃ A : CMatrix m, ∀ X, (normalizedTrace (A * X)).re = f X := by
  let k : CMatrix m →ₗ[ℂ] ℂ := LinearMap.extendTo𝕜' f
  let F : CMatrix m →ₗ[ℂ] CMatrix m := k.smulRight 1
  let z := LinearMap.adjoint (matrixMapHilbert F).toLinearMap
    (finiteMatrixHilbertEquiv m 1)
  let A := star ((finiteMatrixHilbertEquiv m).symm z)
  refine ⟨A, fun X => ?_⟩
  have h : normalizedTrace (A * X) = normalizedTrace (star 1 * F X) :=
    LinearMap.adjoint_inner_left (matrixMapHilbert F).toLinearMap
      (finiteMatrixHilbertEquiv m X) (finiteMatrixHilbertEquiv m 1)
  rw [h, star_one, one_mul, show F X = k X • (1:CMatrix m) from rfl,
    normalizedTrace_smul, normalizedTrace_one, mul_one]
  change ((f X:ℂ) - Complex.I * f (Complex.I • X)).re = f X
  simp

theorem positive (f : CMatrix m →ₗ[ℝ] ℝ) (h : ∀ X, 0 ≤ X → 0 ≤ f X) :
    ∃ D : CMatrix m, 0 ≤ D ∧ ∀ X, IsSelfAdjoint X → (normalizedTrace (D * X)).re = f X := by
  obtain ⟨B,hb⟩ := density f
  let A := (1/2:ℝ) • (B + star B)
  have ha : IsSelfAdjoint A := by
    change star ((1/2:ℝ) • (B + star B)) = _
    rw [star_smul,star_trivial,star_add,star_star,add_comm]
  have ht (X : CMatrix m) (hx : IsSelfAdjoint X) :
      (normalizedTrace (A * X)).re = f X := by
    have hs : (normalizedTrace (star B * X)).re = f X := by
      rw [normalizedTrace_mul_comm,←hx.star_eq,←StarMul.star_mul,normalizedTrace_star,hx.star_eq]
      exact hb X
    unfold A
    rw [smul_mul_assoc,normalizedTrace_real_smul,add_mul,
      normalizedTrace_add,Complex.add_re,hb,hs]
    ring
  refine ⟨A,?_,ht⟩
  have hp := h A⁻ (CFC.negPart_nonneg A)
  have hn : A⁻ * A = 0 - star A⁻ * A⁻ := by
    calc
      _ = A⁻ * (A⁺ - A⁻) := congrArg (A⁻ * ·) (CFC.posPart_sub_negPart A ha).symm
      _ = _ := by rw [mul_sub,CFC.negPart_mul_posPart,(CFC.negPart_nonneg A).isSelfAdjoint.star_eq]
  rw [←ht _ (CFC.negPart_nonneg A).isSelfAdjoint,normalizedTrace_mul_comm,hn,
    normalizedTrace_sub,normalizedTrace_zero,normalizedTrace_gram,Complex.sub_re,
    Complex.zero_re,Complex.ofReal_re] at hp
  have hz : hsNorm A⁻ ^ 2 = 0 := by linarith only [hp,sq_nonneg (hsNorm A⁻)]
  exact (CFC.negPart_eq_zero_iff A ha).mp ((hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hz))

end MIPStar.Connes.Charge

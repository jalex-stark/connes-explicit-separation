import Connes.Dinur.Bridge
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A unitary carrying two orthogonally supported matrices of equal Gram
   to each other. No invertibility assumption is needed. -/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgePVM

open MIPStar.Connes.Dinur.Bridge Matrix
open scoped MatrixOrder InnerProductSpace

private theorem lin_mul {m n p : Type} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (B : Matrix m n ℂ) (C : Matrix n p ℂ) :
    toEuclideanLin (B * C) = (toEuclideanLin B).comp (toEuclideanLin C) :=
  Matrix.toLpLin_mul_same 2 B C

private theorem lin_one {m : Type} [Fintype m] [DecidableEq m] :
    toEuclideanLin (1 : Op m) = LinearMap.id := Matrix.toLpLin_one 2

/-- Reflect through the orthogonal complement of the range of X−Y.
The difference changes sign while the sum stays fixed. -/
theorem reflect {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]
    (X Y : Matrix τ ι ℂ) (h : (X - Y)ᴴ * (X + Y) = 0) :
    ∃ U : Op τ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * X = Y := by
  let K := LinearMap.range (toEuclideanLin (X - Y))
  let R := Kᗮ.reflection
  let U : Op τ := toEuclideanLin.symm R.toLinearMap
  have hu : toEuclideanLin U = R.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hv : toEuclideanLin Uᴴ = R.symm.toLinearMap := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, hu, R.adjoint_toLinearMap_eq_symm]
  refine ⟨U, ?_, ?_, ?_⟩
  · apply toEuclideanLin.injective
    rw [lin_mul, lin_one, hu, hv]
    exact LinearMap.ext fun x => R.symm_apply_apply x
  · apply toEuclideanLin.injective
    rw [lin_mul, lin_one, hu, hv]
    exact LinearMap.ext fun x => R.apply_symm_apply x
  apply toEuclideanLin.injective
  rw [lin_mul, hu]
  refine LinearMap.ext fun v => ?_
  let x := toEuclideanLin X v
  let y := toEuclideanLin Y v
  change R x = y
  have hsub : R (x - y) = -(x - y) := by
    apply Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
    exact ⟨v, by rw [map_sub]; rfl⟩
  have hadd : R (x + y) = x + y := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply (K.mem_orthogonal _).mpr
    rintro _ ⟨z, rfl⟩
    have hxy : x + y = toEuclideanLin (X + Y) v := by rw [map_add]; rfl
    rw [hxy, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
      ← lin_mul, h, map_zero, LinearMap.zero_apply, inner_zero_right]
  apply smul_right_injective (EuclideanSpace ℂ τ) (two_ne_zero : (2 : ℂ) ≠ 0)
  simp only [two_smul]
  calc
    R x + R x = R (x + y) + R (x - y) := by rw [map_add, map_sub]; abel
    _ = y + y := by rw [hadd, hsub]; abel

#print axioms reflect
end MIPStar.Connes.Dinur.BridgePVM

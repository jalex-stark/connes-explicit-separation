/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixUnitaryDouble.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import GaoYuZhi.MatrixDiagonalDouble

/-!
# Self-adjoint unitary doubling and commutator norms

The actual block matrix [0 U; U* 0] is a self-adjoint involution.
Its commutator with the doubled diagonal matrix has the same normalized
Hilbert--Schmidt norm as the original commutator. One column block of
the resolvent commutator costs at most a factor two after squaring.
-/

@[expose] public section
namespace MIPStar.Connes.AltPort

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : Nat}

theorem matrixUnitaryDouble_commutator (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixUnitaryDouble U * matrixDiagonalDouble d X - matrixDiagonalDouble d X * matrixUnitaryDouble U =
      matrixDoubleBlocks d 0 (U.val * X - X * U.val) (star U.val * X - X * star U.val) 0 := by
  simp only [matrixUnitaryDouble, matrixDiagonalDouble_apply, matrixDoubleBlocks_mul,
    matrixDoubleBlocks_sub, zero_mul, mul_zero, zero_add, add_zero, sub_zero]

theorem matrixUnitaryDouble_commutator_column (U : UnitaryMatrix d) (X F : CMatrix d) :
    (matrixUnitaryDouble U * matrixDiagonalDouble d X - matrixDiagonalDouble d X * matrixUnitaryDouble U) *
      matrixDiagonalDouble d F = matrixDoubleBlocks d 0 ((U.val * X - X * U.val) * F)
        ((star U.val * X - X * star U.val) * F) 0 := by
  rw [matrixUnitaryDouble_commutator, matrixDiagonalDouble_apply, matrixDoubleBlocks_mul]
  simp only [zero_mul, mul_zero, zero_add, add_zero]

theorem matrixUnitaryDouble_commutator_hsNorm_sq [NeZero d] (U : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (matrixUnitaryDouble U * matrixDiagonalDouble d X - matrixDiagonalDouble d X * matrixUnitaryDouble U) ^ 2 =
      hsNorm (U.val * X - X * U.val) ^ 2 := by
  rw [matrixUnitaryDouble_commutator, matrixDoubleBlocks_hsNorm_sq, hsNorm_unitary_star_commutator]
  simp only [hsNorm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
  ring

theorem matrixUnitaryDouble_commutator_column_lower [NeZero d] (U : UnitaryMatrix d) (X F : CMatrix d) :
    hsNorm ((U.val * X - X * U.val) * F) ^ 2 ≤
      2 * hsNorm ((matrixUnitaryDouble U * matrixDiagonalDouble d X -
        matrixDiagonalDouble d X * matrixUnitaryDouble U) * matrixDiagonalDouble d F) ^ 2 := by
  rw [matrixUnitaryDouble_commutator_column, matrixDoubleBlocks_hsNorm_sq]
  simp only [hsNorm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
  nlinarith [sq_nonneg (hsNorm ((star U.val * X - X * star U.val) * F))]

end MIPStar.Connes.AltPort

module

public import Connes.Dilate.Statement

@[expose] public section
/-! Vectorization identity from SQUARES.md §3.
The shared state is a rectangular matrix. Bob's operation is on the right and
is transposed. All Hilbert–Schmidt norms have denominator one. -/
namespace MIPStar.Connes.Dilate

open Matrix ThomGame.Analysis
open scoped Kronecker
noncomputable section

variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Regard a shared state as a rectangular matrix, keeping the order of both indices. -/
def rect (ψ : ι × κ → ℂ) : Matrix ι κ ℂ := Matrix.of fun i k => ψ (i,k)

theorem rect_norm (ψ : ι × κ → ℂ) : rectHSNorm 1 (rect ψ)^2 = (star ψ ⬝ᵥ ψ).re := by
  rw [rectHSNorm_sq, Nat.cast_one, div_one,dotProduct,Fintype.sum_prod_type]
  simp only [rect, of_apply, Complex.re_sum, Pi.star_apply, RCLike.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

omit [Fintype μ] [Fintype ν] in
theorem rect_action (A : Matrix μ ι ℂ) (B : Matrix ν κ ℂ) (ψ : ι × κ → ℂ) :
    rect ((A ⊗ₖ B) *ᵥ ψ) = A * rect ψ * Bᵀ := by
  ext i k
  simp only [rect,of_apply,mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,
    Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A rectangular coefficient norm computes the original tensor-product probability. -/
theorem rect_probability (A : Matrix μ ι ℂ) (B : Matrix ν κ ℂ) (ψ : ι × κ → ℂ) :
    rectHSNorm 1 (A * rect ψ * Bᵀ)^2 =
      (star ψ ⬝ᵥ (((Aᴴ * A) ⊗ₖ (Bᴴ * B)) *ᵥ ψ)).re := by
  rw [← rect_action, rect_norm,star_mulVec,← dotProduct_mulVec,
    mulVec_mulVec,conjTranspose_kronecker,← mul_kronecker_mul]

/-- A pair of local isometries leaves the norm of a bipartite state unchanged. -/
theorem rect_normalized [DecidableEq ι] [DecidableEq κ] (A : Matrix μ ι ℂ)
    (B : Matrix ν κ ℂ) (ψ : ι × κ → ℂ) (hA : Aᴴ*A = 1) (hB : Bᴴ*B = 1)
    (hψ : star ψ ⬝ᵥ ψ = 1) : rectHSNorm 1 (A * rect ψ * Bᵀ) = 1 := by
  have h := rect_probability A B ψ
  rw [hA,hB,one_kronecker_one,one_mulVec,hψ,Complex.one_re] at h
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith only [rectHSNorm_nonneg 1 (A*rect ψ*Bᵀ)])

#print axioms rect_probability
#print axioms rect_normalized

end
end MIPStar.Connes.Dilate

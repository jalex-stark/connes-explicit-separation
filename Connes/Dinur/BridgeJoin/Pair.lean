import Connes.Dinur.Bridge

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Finite-dimensional tensor estimates in the basis used by QStrategy. -/

variable {ι κ U V I : Type} [Fintype ι] [Fintype κ] [Fintype U] [Fintype V] [Fintype I]

def sq (v : ι → ℂ) : ℝ := (star v ⬝ᵥ v).re

def pair (v : ι × κ → ℂ) (A : Op ι) (B : Op κ) : ℝ :=
  (star v ⬝ᵥ (A ⊗ₖ B) *ᵥ v).re

theorem sq_norm (v : ι → ℂ) : sq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
  rw [EuclideanSpace.inner_eq_star_dotProduct, ← RCLike.ofReal_pow, dotProduct_comm] at h
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

theorem sq_nonnegative (v : ι → ℂ) : 0 ≤ sq v := by rw [sq_norm]; exact sq_nonneg _

theorem dot_sq (v : ι → ℂ) : star v ⬝ᵥ v = (sq v : ℂ) := by
  classical
  have h := Complex.nonneg_iff.mp ((show (1 : Op ι).PosSemidef from by
    classical exact PosSemidef.one).dotProduct_mulVec_nonneg v)
  simp only [one_mulVec] at h
  exact Complex.ext rfl h.2.symm

theorem pair_one [DecidableEq ι] [DecidableEq κ] (v : ι × κ → ℂ) :
    pair v 1 1 = sq v := by rw [pair, one_kronecker_one, one_mulVec, sq]

theorem pair_nn (v : ι × κ → ℂ) {A : Op ι} {B : Op κ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ pair v A B := by
  exact (Complex.nonneg_iff.mp ((ha.posSemidef.kronecker hb.posSemidef).dotProduct_mulVec_nonneg v)).1

theorem pair_sum_l (v : ι × κ → ℂ) (A : I → Op ι) (B : Op κ) :
    pair v (∑ i, A i) B = ∑ i, pair v (A i) B := by
  have h : (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B := by
    ext x y
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  simp only [pair,h, sum_mulVec, dotProduct_sum, Complex.re_sum]

theorem pair_sum_r (v : ι × κ → ℂ) (A : Op ι) (B : I → Op κ) :
    pair v A (∑ i, B i) = ∑ i, pair v A (B i) := by
  have h : A ⊗ₖ (∑ i, B i) = ∑ i, A ⊗ₖ B i := by
    ext x y
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
  simp only [pair,h, sum_mulVec, dotProduct_sum, Complex.re_sum]

theorem pair_smul_l (v : ι × κ → ℂ) (A : Op ι) (B : Op κ) (r : ℝ) :
    pair v (r • A) B = r * pair v A B := by
  simp [pair, smul_kronecker, smul_mulVec, dotProduct_smul, Complex.real_smul]

theorem pair_smul_r (v : ι × κ → ℂ) (A : Op ι) (B : Op κ) (r : ℝ) :
    pair v A (r • B) = r * pair v A B := by
  simp [pair, kronecker_smul, smul_mulVec, dotProduct_smul, Complex.real_smul]

omit [Fintype ι] [Fintype κ] [Fintype U] [Fintype V] in
theorem tensor_sub_l (A B : Matrix U ι ℂ) (C : Matrix V κ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

omit [Fintype ι] [Fintype κ] [Fintype U] [Fintype V] in
theorem tensor_sub_r (A : Matrix U ι ℂ) (B C : Matrix V κ ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp only [kroneckerMap_apply, Matrix.sub_apply, mul_sub]

theorem pair_sub_l (v : ι × κ → ℂ) (A B : Op ι) (C : Op κ) :
    pair v (A - B) C = pair v A C - pair v B C := by
  simp only [pair, tensor_sub_l, sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem pair_sub_r (v : ι × κ → ℂ) (A : Op ι) (B C : Op κ) :
    pair v A (B - C) = pair v A B - pair v A C := by
  simp only [pair, tensor_sub_r, sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem pair_le_l (v : ι × κ → ℂ) {A B : Op ι} {C : Op κ} (h : A ≤ B) (hc : 0 ≤ C) :
    pair v A C ≤ pair v B C := by
  rw [← sub_nonneg, ← pair_sub_l]
  exact pair_nn _ (sub_nonneg.mpr h) hc

theorem pair_le_r (v : ι × κ → ℂ) {A : Op ι} {B C : Op κ} (ha : 0 ≤ A) (h : B ≤ C) :
    pair v A B ≤ pair v A C := by
  rw [← sub_nonneg, ← pair_sub_r]
  exact pair_nn _ ha (sub_nonneg.mpr h)

theorem pair_mix_l (v : ι × κ → ℂ) (r : I → ℝ) (A : I → Op ι) (B : Op κ) :
    pair v (mix r A) B = ∑ i, r i * pair v (A i) B := by
  simp only [mix, pair_sum_l, pair_smul_l]

theorem pair_mix_r (v : ι × κ → ℂ) (r : I → ℝ) (A : Op ι) (B : I → Op κ) :
    pair v A (mix r B) = ∑ i, r i * pair v A (B i) := by
  simp only [mix, pair_sum_r, pair_smul_r]

theorem pair_factor (v : ι × κ → ℂ) (A : Matrix U ι ℂ) (B : Matrix V κ ℂ)
    (P : Op U) (Q : Op V) :
    pair ((A ⊗ₖ B) *ᵥ v) P Q = pair v (Aᴴ * P * A) (Bᴴ * Q * B) := by
  simp only [pair, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    conjTranspose_kronecker, mul_kronecker_mul, Matrix.mul_assoc]

theorem sq_factor (v : ι × κ → ℂ) (A : Matrix U ι ℂ) (B : Matrix V κ ℂ) :
    sq ((A ⊗ₖ B) *ᵥ v) = pair v (gram A) (gram B) := by
  classical
  rw [← pair_one, pair_factor, Matrix.mul_one, Matrix.mul_one, gram, gram]

#print axioms pair_factor
#print axioms sq_factor

end MIPStar.Connes.Dinur.BridgeJoin

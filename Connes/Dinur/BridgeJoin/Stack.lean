import Connes.Dinur.BridgeJoin.Event

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! The flag, the summary, and the two seeds form a single branch label.
Make both copies in the tensor factors, and use the same local projectors
on every vector. -/

variable {ι κ A B C : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

def blocks (P : C → Projectors A ι) : Projectors A (ι × C) where
  E a := blockDiagonal fun c => (P c).E a
  pos a := by
    let D : C → Op ι := fun c => (P c).E a
    have h : (blockDiagonal D)ᴴ * blockDiagonal D = blockDiagonal D := by
      rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
      exact congrArg blockDiagonal (funext fun c => by
        rw [show (D c)ᴴ = D c from ((P c).pos _).posSemidef.isHermitian.eq]
        exact (P c).proj _)
    exact h ▸ (posSemidef_conjTranspose_mul_self (blockDiagonal D)).nonneg
  sum := by
    let M : A → C → Op ι := fun a c => (P c).E a
    have h : ∑ a, M a = 1 := by
      ext1 c
      rw [Finset.sum_apply]
      exact (P c).sum
    change ∑ a, blockDiagonalAddMonoidHom ι ι C ℂ (M a) = 1
    rw [← map_sum, h]
    exact blockDiagonal_one
  proj a := by
    rw [← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun c => (P c).proj a)

omit [Fintype ι] [Fintype C] in
def inject (c : C) : Matrix (ι × C) ι ℂ :=
  of fun i j => if i.2 = c then (1 : Op ι) i.1 j else 0

theorem blocks_compress (M : C → Op ι) (c d : C) :
    (inject c)ᴴ * blockDiagonal M * inject d = if c = d then M c else 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [inject, Matrix.of_apply, mul_ite, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, blockDiagonal_apply, Matrix.one_apply, mul_zero, mul_one]
  by_cases h : c = d
  · subst d
    simp
  · simp [h,Ne.symm h]

omit [DecidableEq ι] [DecidableEq κ] in
theorem root_smul_sq (p : ℝ) (hp : 0 ≤ p) (v : ι × κ → ℂ) :
    sq (Real.sqrt p • v) = p * sq v := by
  rw [sq, star_smul, star_trivial, smul_dotProduct, dotProduct_smul, smul_smul,
    Real.mul_self_sqrt hp]
  simp [Complex.real_smul,sq]

def stack (p : C → ℝ) (u : C → ι × κ → ℂ) : (ι × C) × (κ × C) → ℂ :=
  ∑ c, Real.sqrt (p c) • ((inject c ⊗ₖ inject c) *ᵥ u c)

theorem stack_sub (p : C → ℝ) (u w : C → ι × κ → ℂ) :
    stack p u - stack p w = stack p (fun c => u c - w c) := by
  simp only [stack, Matrix.mulVec_sub, smul_sub, sum_sub_distrib]

theorem stack_pair (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (u : C → ι × κ → ℂ)
    (M : C → Op ι) (N : C → Op κ) :
    pair (stack p u) (blockDiagonal M) (blockDiagonal N) =
      ∑ c, p c * pair (u c) (M c) (N c) := by
  simp only [stack, pair, star_sum, Matrix.mulVec_sum, sum_dotProduct, dotProduct_sum, Complex.re_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single c]
  · rw [star_smul, star_trivial, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_smul, Real.mul_self_sqrt (hp c)]
    have h := pair_factor (u c) (inject c) (inject c) (blockDiagonal M) (blockDiagonal N)
    rw [blocks_compress,blocks_compress,if_pos rfl,if_pos rfl] at h
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact congrArg (p c * ·) h
  · intro d _ h
    rw [star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, star_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, blocks_compress, if_neg h]
    simp
  · simp

theorem stack_sq (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (u : C → ι × κ → ℂ) :
    sq (stack p u) = ∑ c, p c * sq (u c) := by
  have h := stack_pair p hp u (1 : C → Op ι) (1 : C → Op κ)
  simpa only [blockDiagonal_one, Pi.one_apply, pair_one] using h

#print axioms blocks
#print axioms stack_pair
#print axioms stack_sq
end MIPStar.Connes.Dinur.BridgeJoin

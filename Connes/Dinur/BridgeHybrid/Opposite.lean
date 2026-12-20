import Connes.Dinur.BridgeHybrid.Stack

/-! The exact price of passing through a copy on the opposite side. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B S ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype S] [DecidableEq S]

omit [DecidableEq ι] in
private theorem sq_difference (v w : ι → ℂ) :
    BridgeJoin.sq (v - w) = BridgeJoin.sq v + BridgeJoin.sq w -
      (star v ⬝ᵥ w).re - (star w ⬝ᵥ v).re := by
  simp only [BridgeJoin.sq, star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]
  ring

private theorem sq_cross (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (a : A) (b : B) :
    BridgeJoin.sq ((P.E a ⊗ₖ (1 : Op κ)) *ᵥ v - ((1 : Op ι) ⊗ₖ Q.E b) *ᵥ v) =
      pair v (P.E a) 1 + pair v 1 (Q.E b) - 2 * pair v (P.E a) (Q.E b) := by
  have h1 : (star ((P.E a ⊗ₖ (1 : Op κ)) *ᵥ v) ⬝ᵥ (((1 : Op ι) ⊗ₖ Q.E b) *ᵥ v)).re =
      pair v (P.E a) (Q.E b) := by
    rw [pair, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
      proj_star, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : (star (((1 : Op ι) ⊗ₖ Q.E b) *ᵥ v) ⬝ᵥ ((P.E a ⊗ₖ (1 : Op κ)) *ᵥ v)).re =
      pair v (P.E a) (Q.E b) := by
    rw [pair, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
      conjTranspose_one, proj_star, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [sq_difference, h1, h2]
  simp only [sq_factor, gram, proj_star, P.proj, Q.proj, conjTranspose_one, Matrix.one_mul]
  ring

def mismatch (a b : S) : Bool := decide (a ≠ b)

theorem mismatch_decomp (v : ι × κ → ℂ) (P : Projectors S ι) (Q : Projectors S κ) :
    event v P Q mismatch + (∑ a, pair v (P.E a) (Q.E a)) = BridgeJoin.sq v := by
  rw [← pair_one, ← P.sum, ← Q.sum, pair_sum_l, event, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [pair_sum_r]
  have diag : pair v (P.E a) (Q.E a) =
      ∑ b, if a = b then pair v (P.E a) (Q.E b) else 0 := by simp
  rw [diag, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases he : a = b <;> simp [mismatch, he]

/-- Opposite copies disagree at exactly half the squared chord length. -/
theorem opposite_sq (v : ι × κ → ℂ) (P : Projectors S ι) (Q : Projectors S κ) :
    chord (leftArray v P) (rightArray v Q) ^ 2 = 2 * event v P Q mismatch := by
  rw [chord_sq, leftArray, rightArray, stack_sub, sq_stack]
  simp only [sq_cross, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
    ← pair_sum_l, ← pair_sum_r, P.sum, Q.sum, pair_one]
  linarith only [mismatch_decomp v P Q]

theorem opposite (v : ι × κ → ℂ) (P : Projectors S ι) (Q : Projectors S κ) :
    chord (leftArray v P) (rightArray v Q) = Real.sqrt 2 * Real.sqrt (event v P Q mismatch) := by
  rw [← Real.sqrt_sq (chord_nn _ _), opposite_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Any larger comparison-failure event pays for the readout disagreement. -/
theorem copy_le (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (f : A → S) (g : B → S) (bad : A → B → Bool)
    (h : ∀ a b, f a ≠ g b → bad a b = true) :
    chord (leftArray v (group P f)) (rightArray v (group Q g)) ≤
      Real.sqrt 2 * Real.sqrt (event v P Q bad) := by
  rw [opposite, event_group]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (event_mono v P Q fun a b hd => h a b (of_decide_eq_true hd))

#print axioms opposite_sq
#print axioms opposite
#print axioms copy_le

end MIPStar.Connes.Dinur.BridgeHybrid

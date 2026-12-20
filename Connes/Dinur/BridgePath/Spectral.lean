import Connes.Dinur.BridgePath.Square

/-! Comparing two mask distributions by splitting the chord in the joint
spectral PVM of the two parity measurements. The two input vectors can be
arbitrary. They need not be eigenvectors of any of the projections. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {Ω A B ι κ : Type} [Fintype Ω]

def freq (w : Ω → ℝ) (f : Ω → Bool) := ∑ o, if f o then w o else 0

/-- Domination of each of the two sign probabilities separately. -/
structure Dominates (p q : Ω → ℝ) (k : ℝ) (f : Ω → Bool) : Prop where
  neg : k * freq q f ≤ freq p f
  pos : k * freq q (fun o => !(f o)) ≤ freq p (fun o => !(f o))

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

theorem proj_obs (P : Projectors A ι) (f : A → Bool) (a : A) :
    P.E a * obs P f = sgn (f a) • P.E a := by
  have h := congrArg Matrix.conjTranspose (obs_apply P f a)
  simpa only [conjTranspose_mul, proj_star, obs_star, conjTranspose_smul, star_trivial] using h

theorem projected_sq (P : Projectors A ι) (Q : Projectors B κ)
    (a : A) (b : B) (v : ι × κ → ℂ) :
    BridgeJoin.sq ((P.E a ⊗ₖ Q.E b) *ᵥ v) = pair v (P.E a) (Q.E b) := by
  rw [sq_factor, gram, gram, proj_star, proj_star, P.proj, Q.proj]

theorem projected_chord (X Y : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (f : A → Bool) (g : B → Bool) (a : A) (b : B) :
    pair (X - joint P Q f g *ᵥ Y) (P.E a) (Q.E b) =
      if f a ^^ g b then pair (X + Y) (P.E a) (Q.E b) else pair (X - Y) (P.E a) (Q.E b) := by
  have h : (P.E a ⊗ₖ Q.E b) * joint P Q f g = sgn (f a ^^ g b) • (P.E a ⊗ₖ Q.E b) := by
    rw [joint, ← mul_kronecker_mul, proj_obs, proj_obs, smul_kronecker, kronecker_smul,
      smul_smul, sgn_xor]
  rw [← projected_sq, Matrix.mulVec_sub, mulVec_mulVec, h, Matrix.smul_mulVec]
  by_cases hs : (f a ^^ g b) = true
  · rw [if_pos hs, ← projected_sq, Matrix.mulVec_add]
    simp [sgn, hs]
  · rw [if_neg hs, ← projected_sq, Matrix.mulVec_sub]
    simp [sgn, hs]

private theorem binary_average (p : Ω → ℝ) (f : Ω → Bool) (x y : ℝ) :
    (∑ o, p o * (if f o then x else y)) =
      freq p f * x + freq p (fun o => !(f o)) * y := by
  rw [freq, freq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun o _ => ?_
  by_cases h : f o = true <;> simp [h]

theorem split_chord (X Y : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (p : Ω → ℝ) (f : Ω → A → Bool) (g : Ω → B → Bool) :
    (∑ o, p o * chord X (joint P Q (f o) (g o) *ᵥ Y) ^ 2) =
      ∑ a, ∑ b, (freq p (fun o => f o a ^^ g o b) * pair (X+Y) (P.E a) (Q.E b)
        + freq p (fun o => !(f o a ^^ g o b)) * pair (X-Y) (P.E a) (Q.E b)) := by
  have each (o : Ω) : chord X (joint P Q (f o) (g o) *ᵥ Y) ^ 2 =
      ∑ a, ∑ b, if f o a ^^ g o b then pair (X+Y) (P.E a) (Q.E b)
        else pair (X-Y) (P.E a) (Q.E b) := by
    rw [chord_sq, ← pair_one, ← P.sum, ← Q.sum, pair_sum_l]
    simp only [pair_sum_r, projected_chord]
  simp only [each, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  exact binary_average p (fun o => f o a ^^ g o b) _ _

/-- No commutation between the two original endpoint measurements on the
same side is required. Their action is already included in X and Y. -/
theorem compare_chord (X Y : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (p q : Ω → ℝ) (f : Ω → A → Bool) (g : Ω → B → Bool) (k : ℝ)
    (h : ∀ a b, Dominates p q k (fun o => f o a ^^ g o b)) :
    k * (∑ o, q o * chord X (joint P Q (f o) (g o) *ᵥ Y) ^ 2) ≤
      ∑ o, p o * chord X (joint P Q (f o) (g o) *ᵥ Y) ^ 2 := by
  rw [split_chord, split_chord]
  simp only [Finset.mul_sum, mul_add, ← mul_assoc]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_right (h a b).neg (pair_nn _ (P.pos _) (Q.pos _)))
    (mul_le_mul_of_nonneg_right (h a b).pos (pair_nn _ (P.pos _) (Q.pos _)))

#print axioms compare_chord
end MIPStar.Connes.Dinur.BridgePath

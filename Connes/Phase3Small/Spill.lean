import Connes.Phase3Small.Staging

/-! Three disjoint target sectors. For one of them the total leakage
from the other two is small. All comparisons use the rectangular
Hilbert-Schmidt norm, so no assumptions about local dimensions enter. -/
namespace MIPStar.Connes.Phase3Small.Spill
open Square Matrix AltPort
noncomputable section
variable {d k : ℕ} {A : ℝ} {X Y Z : Rect d k} {P Q : M d}

theorem pyth (p : IsStarProjection P) (X Y : Rect d k) :
    size (X-P*X + P*Y)^2 = size (X-P*X)^2 + size (P*Y)^2 := by
  have id : P*P=P := p.isIdempotentElem
  have adj : Pᴴ=P := p.isSelfAdjoint
  have h : (X-P*X)ᴴ * -(P*Y) = 0 := by
    rw [conjTranspose_sub,conjTranspose_mul,adj,Matrix.mul_neg,Matrix.sub_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc P P,id,sub_self,neg_zero]
  rw [← sub_neg_eq_add,size,rectHSNorm_sub_sq,h,matrixTraceReal_gram,matrixTraceReal_gram]
  change _ + size (-(P*Y)) ^ 2 - _ = _ + _
  rw [size_neg]
  simp [matrixTraceReal,size]

theorem split (p : IsStarProjection P) (X : Rect d k) :
    size X ^ 2 = size (X-P*X)^2 + size (P*X)^2 := by
  simpa only [sub_add_cancel] using pyth p X X

theorem pair (p : IsStarProjection P) (q : IsStarProjection Q) (h : Q*P = 0)
    (X : Rect d k) : size (P*X)^2 + size (Q*X)^2 ≤ size X ^ 2 := by
  have e : Square.Close (size (X-P*X)) X (P*X) := le_rfl
  have a := e.lproj q
  rw [Square.Close,← Matrix.mul_assoc,h,Matrix.zero_mul,sub_zero] at a
  rw [split p X,add_comm]
  exact add_le_add_left (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) a 2) _

theorem add_sq (U V : Rect d k) :
    size (U+V)^2 ≤ 2*(size U ^ 2 + size V ^ 2) := by
  have q := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (rectHSNorm_add_le 1 U V) 2
  change size (U+V)^2 ≤ (size U + size V)^2 at q
  nlinarith only [q,sq_nonneg (size U - size V)]

theorem bound (p : IsStarProjection P) (X Y Z : Rect d k) :
    size (X-P*X + P*(Y+Z))^2 ≤ size X^2 + 2*(size (P*Y)^2 + size (P*Z)^2) := by
  rw [pyth p,Matrix.mul_add]
  exact add_le_add (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (split p X).symm.le) (add_sq _ _)

theorem select {R : M d} (p : IsStarProjection P) (q : IsStarProjection Q) (r : IsStarProjection R)
    (h₁ : Q*P=0) (h₂ : R*P=0) (h₃ : R*Q=0)
    (hX : size X ≤ A) (hY : size Y ≤ A) (hZ : size Z ≤ A) :
    size (X-P*X + P*(Y+Z)) ≤ 7/4*A ∨
    size (Y-Q*Y + Q*(X+Z)) ≤ 7/4*A ∨
    size (Z-R*Z + R*(X+Y)) ≤ 7/4*A := by
  have a : 0 ≤ 7/4*A := mul_nonneg (by norm_num) ((rectHSNorm_nonneg _ _).trans hX)
  have b := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) hX 2
  have c := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) hY 2
  have e := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) hZ 2
  by_contra! bad
  have f := pow_lt_pow_left₀ bad.1 a (by decide : 2 ≠ 0)
  have g := pow_lt_pow_left₀ bad.2.1 a (by decide : 2 ≠ 0)
  have h := pow_lt_pow_left₀ bad.2.2 a (by decide : 2 ≠ 0)
  linarith only [b,c,e,f,g,h,sq_nonneg A,pair q r h₃ X,pair p r h₂ Y,pair p q h₁ Z,
    bound p X Y Z,bound q Y X Z,bound r Z X Y]

#print axioms select
end
end MIPStar.Connes.Phase3Small.Spill

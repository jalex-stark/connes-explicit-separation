import Connes.Round

/-! Declarations formerly in `Connes.Round` that no main theorem uses. -/

/-! A matrix estimate for passing from order-four moments to unitary
approximations of a partial group multiplication table. There is no
bound on the operator norms of the original matrices. -/
namespace MIPStar.ConnesRound

open Microstate Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {I : Type} [Fintype I]

variable [DecidableEq I]

/-- Squared error in the column Gram identity. -/
def defect (A : Mat I) := q (Aᴴ * A - 1)

/-- Simultaneous second and fourth moment estimates after rounding. -/
structure Rounds (A : Mat I) (U : unitary (Mat I)) : Prop where
  second : q (A - U.val) ≤ defect A
  fourth : q ((A - U.val)ᴴ * (A - U.val)) ≤ defect A

private theorem power_bounds (D : Mat I) (h : D.PosSemidef) :
    q (D - 1) ≤ q (D * D - 1) ∧
    q ((D - 1)ᴴ * (D - 1)) ≤ q (D * D - 1) := by
  have h₁ := prod_pos h (Microstate.square (h.1.sub isHermitian_one))
  have h₂ := q_pos (D * (D - 1))
  simp only [q, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, h.1.eq,
    mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, tr_sub] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

/-- A polar unitary can be chosen even at a singular matrix. -/
theorem polar (A : Mat I) : ∃ U : unitary (Mat I), Rounds A U := by
  obtain ⟨u, hu, h⟩ := QInfo.exists_unitary_mul_abs A
  let U : unitary (Mat I) := ⟨u,hu⟩
  let D := CFC.abs A
  have hd : D.PosSemidef := CFC.sqrt_nonneg _ |>.posSemidef
  have hD : D * D = Aᴴ * A := by
    exact CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have e : A - U.val = U.val * (D - 1) := by rw [mul_sub, mul_one, ← show A = U.val * D from h]
  have hh : U.valᴴ * U.val = 1 := hu.1
  obtain ⟨h₁,h₂⟩ := power_bounds D hd
  rw [hD] at h₁ h₂
  refine ⟨U, ?_, ?_⟩
  · rw [e, q_left]
    exact h₁
  · rw [e, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, hh, one_mul]
    exact h₂

omit [DecidableEq I] in
theorem q_cyclic_square (D : Mat I) : q (D * Dᴴ) = q (Dᴴ * D) := by
  simp only [q, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [rotate D]
  simp only [Matrix.mul_assoc]

theorem q_product (A F : Mat I) :
    2 * q (A * F) ≤ 2 * q F + defect A + q (Fᴴ * F) := by
  let X := Aᴴ * A - 1
  let Y := F * Fᴴ
  have hx : X.IsHermitian := (isHermitian_conjTranspose_mul_self A).sub isHermitian_one
  have h := q_pos (X - Y)
  rw [q_expand, hx.eq] at h
  have e : tr (X * Y) = q (A * F) - q F := by
    rw [show X = Aᴴ * A - 1 from rfl, show Y = F * Fᴴ from rfl, sub_mul, one_mul,
      tr_sub, ← Matrix.mul_assoc, rotate (Aᴴ * A * F), rotate F, q, q, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, show q Y = q (Fᴴ * F) from q_cyclic_square F] at h
  change 2 * q (A * F) ≤ 2 * q F + q X + q (Fᴴ * F)
  linarith

/-- Rounding both sides of a product costs at most three times the
sum of the two Gram defects, in squared distance. -/
theorem round_prod {A B : Mat I} {U V : unitary (Mat I)}
    (ha : Rounds A U) (hb : Rounds B V) :
    q (A * B - U.val * V.val) ≤ 3 * (defect A + defect B) := by
  have h := q_split (A * B) (A * V.val) (U.val * V.val)
  rw [← mul_sub, ← sub_mul, q_right] at h
  linarith only [h, q_product A (B - V.val), ha.second, hb.second, hb.fourth]

/-- Control the error of one multiplication after polar rounding. -/
theorem round_law {A B C : Mat I} {U V W : unitary (Mat I)}
    (ha : Rounds A U) (hb : Rounds B V) (hc : Rounds C W) :
    q (U.val * V.val - W.val) ≤
    6 * (defect A + defect B) + 4 * (q (A * B - C) + defect C) := by
  have h := q_split (U.val * V.val) (A * B) W.val
  rw [q_symm (U.val * V.val) (A * B)] at h
  linarith only [h, round_prod ha hb, q_split (A * B) C W.val, hc.second]

#print axioms polar
#print axioms round_prod
#print axioms round_law

end
end MIPStar.ConnesRound

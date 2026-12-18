module

public import LeanMipstar.Microstate.Trace
public import LeanMipstar.QInfo.TraceNorm
public import LeanMipstar.Game.Basic
public import Mathlib
public import LeanMipstar.Game.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.MeanInequalitiesPow
public import LeanMipstar.QInfo.Helstrom
public import Mathlib.Tactic.FunProp
public import Mathlib.Computability.PartrecCode
public import LeanMipstar.QInfo.PartialTrace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
/-! A matrix estimate for passing from order-four moments to unitary
approximations of a partial group multiplication table. There is no
bound on the operator norms of the original matrices. -/
namespace MIPStar.ConnesRound

open Microstate Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {I : Type} [Fintype I]

/-- Normalized squared Hilbert–Schmidt distance to zero. -/
def q (A : Mat I) : ℝ := tr (Aᴴ * A)

theorem q_pos (A : Mat I) : 0 ≤ q A := tr_pos (posSemidef_conjTranspose_mul_self A)

theorem q_adj (A : Mat I) : q Aᴴ = q A := by
  rw [q, q, conjTranspose_conjTranspose, rotate]

theorem q_symm (A B : Mat I) : q (A - B) = q (B - A) := by
  rw [← neg_sub B A, q, q, conjTranspose_neg, neg_mul_neg]

theorem q_split (A B C : Mat I) : q (A - C) ≤ 2 * (q (A - B) + q (B - C)) := by
  have h := q_pos (A - B - (B - C))
  simp only [q, conjTranspose_sub, sub_mul, mul_sub, tr_sub] at h ⊢
  linarith

theorem tr_adj (A : Mat I) : tr Aᴴ = tr A := by simp [tr]

theorem q_expand (A B : Mat I) : q (A - B) = q A + q B - 2 * tr (Aᴴ * B) := by
  have h := tr_adj (Aᴴ * B)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  simp only [q, conjTranspose_sub, sub_mul, mul_sub, tr_sub, h]
  ring

variable [DecidableEq I]

theorem q_left (U : unitary (Mat I)) (A : Mat I) : q (U.val * A) = q A := by
  have h : U.valᴴ * U.val = 1 := U.prop.1
  rw [q, q, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, h, one_mul]

theorem q_right (U : unitary (Mat I)) (A : Mat I) : q (A * U.val) = q A := by
  have h : U.val * U.valᴴ = 1 := U.prop.2
  rw [← q_adj, conjTranspose_mul, q, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U.val, h, one_mul,
    rotate, q]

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

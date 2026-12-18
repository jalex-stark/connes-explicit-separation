module

public import Connes.Stack.Column
public import Connes.Remedy.Weak
public import Connes.Stack.Transport
public import Connes.Stack.Scale
public import Connes.Charge.Aggregate

@[expose] public section
/-! Moving arbitrary positive tests across a column. All rectangular
energies keep the initial normalizing parameter throughout. -/

namespace MIPStar.Connes.Radius

open ThomGame.Analysis Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h n m : ℕ} {U : Fin h → UnitaryMatrix d} {Q : Fin n → CMatrix d}
variable {ι : Type} [Fintype ι] {X : ι → CMatrix m}

/-- For PSD tests with bounded covariance, the weighted norm of any
rectangular multiplier sums to at most its unweighted norm. -/
theorem covariance (r : ℕ) (D : Matrix (Fin d) (Fin m) ℂ) (hx : ∀ j, 0 ≤ X j)
    (hw : (∑ j, X j * X j) ≤ 1) :
    (∑ j, rectHSNorm r (D * X j)^2) ≤ rectHSNorm r D^2 := by
  have he (j) : rectHSNorm r (D * X j)^2 = matrixTraceReal r (D * (X j * X j) * Dᴴ) := by
    rw [←matrixTraceReal_gram,matrixTraceReal_mul_comm,conjTranspose_mul,
      (hx j).isSelfAdjoint.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  simp only [he,←matrixTraceReal_sum,←Matrix.sum_mul,←Matrix.mul_sum]
  have hh := matrixTraceReal_nonneg r ((nonneg_iff_posSemidef.mpr
    ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr hw)).mul_mul_conjTranspose_same D)))
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,matrixTraceReal_sub,
    matrixTraceReal_mul_comm r D Dᴴ,matrixTraceReal_gram,sub_nonneg] at hh

theorem diagonal_sum (i : ι → Fin n) (F : Fin n → ι → ℝ)
    (hf : ∀ k j, 0 ≤ F k j) : (∑ j, F (i j) j) ≤ ∑ k, ∑ j, F k j := by
  rw [Finset.sum_comm]
  exact sum_le_sum fun j _ => single_le_sum (fun k _ => hf k j) (mem_univ _)

theorem multiple (r : ℕ) (D : Fin n → Matrix (Fin d) (Fin m) ℂ) (i : ι → Fin n)
    (hx : ∀ j, 0 ≤ X j) (hw : (∑ j, X j * X j) ≤ 1) :
    (∑ j, rectHSNorm r (D (i j) * X j)^2) ≤ ∑ k, rectHSNorm r (D k)^2 :=
  (diagonal_sum i (fun k j => rectHSNorm r (D k * X j)^2) (fun _ _ => sq_nonneg _)).trans
    (sum_le_sum fun k _ => covariance r (D k) hx hw)

variable (B : Stack.Column U Q m)

noncomputable def lift (i : Fin n) (X : CMatrix m) := B.J i * X * (B.J i)ᴴ

theorem lift_nonneg (i : Fin n) {Y : CMatrix m} (hy : 0 ≤ Y) : 0 ≤ lift B i Y :=
  nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp hy).mul_mul_conjTranspose_same _)

theorem lift_test (hq : ∀ i, IsStarProjection (Q i)) (i : Fin n) {Y : CMatrix m}
    (hy : Charge.Test (B.E i) Y) : Charge.Test (Q i) (lift B i Y) := by
  refine ⟨lift_nonneg B i hy.1,?_,?_⟩
  · unfold lift
    calc
      _ = B.J i * (((B.J i)ᴴ * B.J i) * Y) * (B.J i)ᴴ := by
        rw [←B.final]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [B.initial,hy.2.1]
  · have hh := Stack.support_ranks (B.initial i) (B.final i) (B.projection i) (hq i)
    rw [←hh]
    exact (Nat.mul_le_mul_left 2 ((Matrix.rank_mul_le_left (B.J i*Y) (B.J i)ᴴ).trans
      (Matrix.rank_mul_le_right _ _))).trans hy.2.2

theorem lift_sq (i : Fin n) {Y : CMatrix m} (hy : Charge.Test (B.E i) Y) :
    lift B i Y * lift B i Y = lift B i (Y*Y) := by
  unfold lift
  rw [Matrix.mul_assoc (B.J i * Y) (B.J i)ᴴ,←Matrix.mul_assoc (B.J i)ᴴ,
    ←Matrix.mul_assoc (B.J i)ᴴ,B.initial,hy.2.1]
  simp only [Matrix.mul_assoc]

end MIPStar.Connes.Radius

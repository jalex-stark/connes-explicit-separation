module

public import Connes.Moment.Step
public import Connes.Refine.Channel

/-! Apply the square-sum estimate to the smoother and its composition
with the trace adjoint. The family members can overlap. -/

@[expose] public section
namespace MIPStar.Connes.Moment

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {β r : ℝ}
variable {ι : Type*} [Fintype ι]

theorem effects (c : Channel U β) (X : ι → CMatrix d)
    (hp : ∀ i, 0 ≤ X i) (hq : ∀ i, X i ≤ 1) (hr : 0 < r)
    (hs : (∑ i, X i) ≤ r • (1 : CMatrix d)) :
    (∑ i, matrixCoordinateEnergy U (c.F (X i))) ≤ r * (16/5*β^2) := by
  have he : Small U c.F (β^2) :=
    fun A _ hA => (Real.sqrt_le_iff.mp (c.defect.energy A hA)).2
  refine square_sum he X (fun i => (hp i).isSelfAdjoint) hr ((Finset.sum_le_sum ?_).trans hs)
  intro i _
  have hm := Commute.mul_nonneg (hp i) (sub_nonneg.mpr (hq i))
    ((Commute.one_right _).sub_right (Commute.refl _))
  rwa [mul_sub,mul_one,sub_nonneg] at hm

theorem symmetric (c : Channel U β) (X : ι → CMatrix d)
    (hp : ∀ i, 0 ≤ X i) (hq : ∀ i, X i ≤ 1) (hr : 0 < r)
    (hs : (∑ i, X i) ≤ r • (1 : CMatrix d)) :
    (∑ i, matrixCoordinateEnergy U (c.symm (X i))) ≤ r * (16/5*β^2) := by
  have ht (i : ι) : c.T (X i) ≤ 1 := by
    have hw := c.pos' _ (sub_nonneg.mpr (hq i))
    rwa [map_sub,c.unital',sub_nonneg] at hw
  refine effects c (fun i => c.T (X i)) (fun i => c.pos' _ (hp i)) ht hr ?_
  have hw := c.pos' _ (sub_nonneg.mpr hs)
  rwa [map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul,c.unital',map_sum,sub_nonneg] at hw

end MIPStar.Connes.Moment

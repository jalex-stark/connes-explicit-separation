module

public import Connes.CrownSmooth

@[expose] public section
/-! FINITE2 (3) and (22). Input and output for one application of the finite
internality argument. Our distances allow the extra factor two used by GYZ. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis RootSOS
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h n : ℕ} {β δ s : ℝ}

/-- Existence of a unital trace-preserving completely positive smoother. -/
def Ready (U : Fin h → UnitaryMatrix d) (β : ℝ) : Prop :=
  ∃ Φ : CMatrix d →CP CMatrix d, Φ 1 = 1 ∧
    (∀ X, normalizedTrace (Φ X) = normalizedTrace X) ∧
    FiniteUCPDefectControl U Φ.toLinearMap ((1/2)^20) β

/-- Tolerance after reconstruction. -/
def tol : ℝ := (1/2)^48

/-- A unital coordinate algebra approximates precisely the small-energy matrices. -/
structure Regular (U : Fin h → UnitaryMatrix d) (A : StarSubalgebra ℂ (CMatrix d)) : Prop where
  distance : ∀ X, matrixOpNorm X ≤ 1 → ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X-Y) ≤ 2048 * Real.sqrt (cost U X) + tol
  energy : ∀ X ∈ A, matrixOpNorm X ≤ 1 → Real.sqrt (cost U X) ≤ tol

/-- Finite implication in the proof of internality. The smoothing and reconstruction
accuracies are separate. It suffices to prove this for one specified β. -/
def Transfer (β : ℝ) : Prop :=
  ∀ {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d),
    Ready U β → ∃ A, Regular U A

namespace Base.Inputs

variable [NeZero d] {B : Base d} (g : B.Inputs δ)
include g

/-- Two unital CP maps from the bounded estimates. -/
theorem ready_pair (u : Good B.powers n s) (v : Good B.shears n s)
    (w : δ ≤ s) (m : 20*s ≤ β) (hp : 0 ≤ β) (q : 2^21*s ≤ β^2) :
    Ready B.H β ∧ Ready B.G β := by
  have k := g.channels u v w m hp q
  exact ⟨⟨matrixMarkovPowerCP B.powers n, matrixLazyMarkov_pow_one B.powers n,
    matrixLazyMarkov_pow_trace B.powers n,k.1⟩,
    ⟨B.smooth n,B.smooth_one n,B.smooth_trace n,k.2⟩⟩

/-- FINITE2 (3). This scale condition works uniformly down to arbitrarily
small positive β. An alternate tuned proof is used at the larger paper tolerance. -/
theorem ready (p : 0 < β) (q : β ≤ (2^100 : ℝ)⁻¹) (w : 2^27*δ ≤ β^16) :
    Ready B.H β ∧ Ready B.G β := by
  obtain ⟨u,v⟩ := g.heat_pair p q w
  have b : β ≤ 1 := q.trans (by norm_num)
  have t : β^16 ≤ β^2 * β := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one p.le b (by decide)
  have r := mul_le_mul_of_nonneg_left q (sq_nonneg β)
  have a : δ ≤ heatError β := by
    unfold heatError
    linarith only [w,t,r,g.pos]
  refine g.ready_pair u v a ?_ p.le ?_
  · unfold heatError
    linarith only [pow_le_pow_of_le_one p.le b (show 1 ≤ (2 : ℕ) by decide),p]
  · unfold heatError
    linarith only [sq_nonneg β]

#print axioms ready_pair
#print axioms ready

end Base.Inputs

end
end MIPStar.Connes.Crown

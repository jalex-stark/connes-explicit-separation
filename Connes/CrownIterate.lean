module

public import Connes.CrownTuned

@[expose] public section
/-! Relative smoothing. Iteration in the completely positive category
preserves the original amplification and trace properties. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h : ℕ} {U : Fin h → UnitaryMatrix d}
  {Φ : CMatrix d →CP CMatrix d} {s : ℝ}

/-- Repeat the same unital completely positive channel. -/
def chain (Φ : CMatrix d →CP CMatrix d) : ℕ → (CMatrix d →CP CMatrix d)
  | 0 => { toLinearMap := LinearMap.id
           map_cstarMatrix_nonneg' := fun _ _ m => m }
  | j+1 => applyAfter (chain Φ j) Φ

theorem chain_succ (j : ℕ) (X : CMatrix d) :
    chain Φ (j+1) X = chain Φ j (Φ X) := rfl

theorem chain_last (j : ℕ) (X : CMatrix d) :
    chain Φ (j+1) X = Φ (chain Φ j X) := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih => rw [chain_succ,ih,chain_succ (Φ := Φ) j X]

/-- One pass contracts the root energy, with a source-dependent
allowance in the distance. -/
structure Improvement (U : Fin h → UnitaryMatrix d) (Φ : CMatrix d →CP CMatrix d)
    (s : ℝ) : Prop where
  pos : 0 ≤ s
  one : Φ 1 = 1
  trace : ∀ X, normalizedTrace (Φ X) = normalizedTrace X
  op : ∀ X, matrixOpNorm X ≤ 1 → matrixOpNorm (Φ X) ≤ 1
  dist : ∀ X, matrixOpNorm X ≤ 1 →
    hsNorm (X-Φ X) ≤ 976 * Real.sqrt (cost U X) + 2*s
  drop : ∀ X, matrixOpNorm X ≤ 1 →
    Real.sqrt (cost U (Φ X)) ≤ Real.sqrt (cost U X)/256 + 2^86*s

namespace Improvement

variable (p : Improvement U Φ s)
include p

theorem unit (j : ℕ) : chain Φ j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [chain_succ,p.one,ih]

theorem preserves (j : ℕ) (X : CMatrix d) :
    normalizedTrace (chain Φ j X) = normalizedTrace X := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih => rw [chain_succ,ih,p.trace]

/-- Telescoping distance estimate. The final energy is kept on the left. -/
theorem distance (j : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X-chain Φ j X) + 1024 * Real.sqrt (cost U (chain Φ j X)) ≤
      1024 * Real.sqrt (cost U X) + j * (2^97*s) := by
  induction j generalizing X with
  | zero =>
    change hsNorm (X-X) + _ ≤ _
    simp only [sub_self,hsNorm_zero,Nat.cast_zero,zero_mul,add_zero,zero_add]
    exact le_rfl
  | succ j ih =>
    have m := ih (Φ X) (p.op X hx)
    rw [chain_succ,Nat.cast_succ]
    linarith only [m,triangle X (Φ X) (chain Φ j (Φ X)),p.dist X hx,p.drop X hx,p.pos,
      Real.sqrt_nonneg (cost U X)]

theorem op_iter (j : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    matrixOpNorm (chain Φ j X) ≤ 1 := by
  induction j generalizing X with
  | zero => exact hx
  | succ j ih => rw [chain_succ]; exact ih _ (p.op _ hx)

/-- Uniform decay for every length and every bounded input. -/
theorem decay (j : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost U (chain Φ j X)) ≤ tiny (8*j) * Real.sqrt (cost U X) + 2^87*s := by
  induction j generalizing X with
  | zero =>
    change Real.sqrt (cost U X) ≤ _
    rw [mul_zero,tiny,pow_zero,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) p.pos)
  | succ j ih =>
    have m := ih X hx
    have w := p.drop _ (p.op_iter j X hx)
    rw [chain_last,Nat.mul_succ,tiny_plus,show tiny 8 = 1/256 by norm_num [tiny]]
    linarith only [m,w,p.pos]

#print axioms distance
#print axioms decay

end Improvement
end
end MIPStar.Connes.Crown

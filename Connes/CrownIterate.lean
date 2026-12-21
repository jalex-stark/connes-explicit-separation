import Connes.CrownTuned

/-! Relative smoothing. Iteration in the completely positive category
preserves the original amplification and trace properties. -/
namespace MIPStar.Connes.Crown

open AltPort
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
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

end Improvement
end
end MIPStar.Connes.Crown

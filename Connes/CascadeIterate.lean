import Connes.CascadeRun

/-! CASCADE §5. Simultaneous displacement and energy estimates
for twelve iterations of a completely positive channel. -/
namespace MIPStar.Connes.Cascade

open AltPort Crown
open Weighted (budget budget_zero)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d r : ℕ} {G : Fin 9 → UnitaryMatrix d} {q : ℝ}

structure Active (G : Fin 9 → UnitaryMatrix d) (Φ : CMatrix d →CP CMatrix d) (q : ℝ) : Prop where
  one : Φ 1 = 1
  trace : ∀ X, normalizedTrace (Φ X) = normalizedTrace X
  op : ∀ X, matrixOpNorm X ≤ 1 → matrixOpNorm (Φ X) ≤ 1
  step : ∀ X, matrixOpNorm X ≤ 1 → Motion G q X (Φ X)

namespace Active

variable {Φ : CMatrix d →CP CMatrix d} (h : Active G Φ q)
include h

theorem unit (n : ℕ) : chain Φ n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain_succ,h.one,ih]

theorem preserves (n : ℕ) (X : CMatrix d) : normalizedTrace (chain Φ n X) = normalizedTrace X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [chain_succ,ih,h.trace]

theorem contracts (n : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    matrixOpNorm (chain Φ n X) ≤ 1 := by
  induction n generalizing X with
  | zero => exact hx
  | succ n ih => rw [chain_succ]; exact ih _ (h.op X hx)

theorem follows (n : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Follows G q (fun i => chain Φ i X) n := by
  intro i _
  change Motion G q (chain Φ i X) (chain Φ (i+1) X)
  rw [chain_last]
  exact h.step _ (h.contracts _ _ hx)

end Active

end
end MIPStar.Connes.Cascade

module

public import Connes.CascadeRun

@[expose] public section
/-! CASCADE §5. Simultaneous displacement and energy estimates
for twelve iterations of a completely positive channel. -/
namespace MIPStar.Connes.Cascade

open ThomGame.Analysis Crown
open Weighted (budget budget_zero)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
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

theorem ready [NeZero d] (hr : r ≤ 3800) (hqr : q = tiny (r+43)) :
    Ready G (tiny r) := by
  subst q
  refine ⟨chain Φ 12,h.unit _,h.preserves _,(tiny_pos _).le,?_,?_⟩
  · intro X hx
    rw [inverse_root,← cost_egy]
    have t := (h.follows 12 X hx).travel (tiny_pos _).le
    have a : ((12:ℕ):ℝ)*((2^39+2^32+2^22)*tiny (r+43)) ≤ tiny r := by
      apply le_trans _ (tiny_mul (m:=43) (n:=r+43) le_rfl)
      rw [Nat.cast_ofNat]
      linarith only [tiny_pos (r+43)]
    exact ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans t).trans
      (add_le_add le_rfl a)
  · intro X hx
    rw [← cost_egy]
    have z : Real.sqrt (cost G X) ≤ budget 0 1 := by
      rw [cost_egy,budget_zero]
      exact (matrixCoordinateEnergy_sqrt_le_hsNorm G X).trans
        ((hsNorm_le_matrixOpNorm X).trans hx)
    have t := h.follows 12 X hx
    rw [show tiny (r+43) = budget (r+11+32) 1 by rw [budget,mul_one]] at t
    have u := t.fast (by norm_num) z (Nat.zero_le _) (by norm_num; omega)
    rw [budget,mul_one] at u
    exact u.trans (tiny_anti (by omega))

end Active

#print axioms Active.ready
end
end MIPStar.Connes.Cascade

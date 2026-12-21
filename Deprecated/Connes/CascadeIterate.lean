import Connes.CascadeIterate
import Deprecated.Connes.CascadeRun

/-! Declarations formerly in `Connes.CascadeIterate` that no main theorem uses. -/

/-! CASCADE §5. Simultaneous displacement and energy estimates
for twelve iterations of a completely positive channel. -/
namespace MIPStar.Connes.Cascade

open AltPort Crown
open Weighted (budget budget_zero)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d r : ℕ} {G : Fin 9 → UnitaryMatrix d} {q : ℝ}

namespace Active

variable {Φ : CMatrix d →CP CMatrix d} (h : Active G Φ q)
include h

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

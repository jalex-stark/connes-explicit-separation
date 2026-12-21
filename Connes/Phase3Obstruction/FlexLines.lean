import Connes.Phase3Obstruction.Flexible

/-!
Adapt SkewLines and SkewPair. The factor two in half_form
divides the quadratic error term. It survives averaging in all four indices.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
open Skew (Link factor link_sq link_grid link_lift_sq grids off)
open FiveSharp (half_form loss_mean mean_difference)
variable {d : ℕ} {X : CMatrix d} {e : ℝ}

theorem linkStep (u v w : UnitaryMatrix d)
    (h : hsNorm (act (v * u) X - act w X) ≤ e) :
    let a := (metric d).dot X (X - act u X)
    let b := (metric d).dot (act v X) (act v X - act w X)
    (a ≤ factor * b + 33/2 * e^2) ∧ (b ≤ factor * a + 33/2 * e^2) := by
  let A := act (v * u) X - act v X
  let B := act w X - act v X
  have hA : (metric d).dot A A = 2 * (metric d).dot X (X - act u X) := by
    unfold A
    rw [act_mul, ← map_sub, act_dot, half_form]
  have hB : (metric d).dot B B = 2 * (metric d).dot (act v X) (act v X - act w X) := by
    unfold B
    rw [(metric d).sub, (metric d).sub', (metric d).sub', (metric d).sub',
      act_dot, act_dot, (metric d).flip (act w X) (act v X)]
    ring
  have hh : hsNorm (A - B) ≤ e := by
    unfold A B
    rwa [sub_sub_sub_cancel_right]
  have hl := link_sq hh
  rw [hA, hB] at hl
  dsimp only
  constructor <;> linarith only [hl.1, hl.2, sq_nonneg e]

variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}
    (p : Flexible δ a b x y X)

include p

end
end MIPStar.Connes.Phase3Obstruction

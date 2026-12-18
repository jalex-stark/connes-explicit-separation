module

public import Connes.SkewLink

@[expose] public section
/-! SKEW §4. The energy comparison on a line needs only
the shifted value, so the shift letter and section can differ. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ThomGame.Analysis
open FiveSharp (half_form loss_mean mean_difference)
noncomputable section
variable {d : ℕ} {X : CMatrix d} {e : ℝ}

theorem link_step (u v w : UnitaryMatrix d)
    (h : hsNorm (act (v * u) X - act w X) ≤ e) :
    Link e ((metric d).dot X (X - act u X))
      ((metric d).dot (act v X) (act v X - act w X)) := by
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
  constructor <;> linarith only [hl.1, hl.2, sq_nonneg e]

theorem link_line (u v : UnitaryMatrix d) (w : F → UnitaryMatrix d)
    (h : ∀ n : F, hsNorm (act (v * u ^ n.val) X - act (w n) X) ≤ e) :
    Link e ((metric d).dot X (loss u X))
      ((metric d).dot (act v X) (act v X - avg (fun n => act (w n) X))) := by
  rw [loss_mean, ← mean_difference]
  exact link_avg fun n => link_step (u ^ n.val) v (w n) (h n)

#print axioms link_line
end
end MIPStar.Connes.Skew

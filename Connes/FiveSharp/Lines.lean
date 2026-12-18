module

public import Connes.FiveSharp.Young

@[expose] public section
/-!
# A cyclic energy compared with its exact grid displacement

The input and every translated value have the same Hilbert–Schmidt norm.
Consequently each polarized term is one half of a squared displacement.
This identity is used before taking any average over powers or over lines.
-/

namespace MIPStar.Connes.FiveSharp

open Crown Crown.Grid ThomGame.Analysis
noncomputable section

variable {d : ℕ} {X : CMatrix d} {e : ℝ}

theorem half_form (U : UnitaryMatrix d) (X : CMatrix d) :
    (metric d).dot (act U X - X) (act U X - X) =
      2 * (metric d).dot X (X - act U X) := by
  rw [(metric d).sub, (metric d).sub', (metric d).sub', (metric d).sub',
    act_dot, (metric d).flip (act U X) X]
  ring

/-- One translated term compared with a grid point of the same norm. -/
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

theorem dot_mean_right (f : F → CMatrix d) (X : CMatrix d) :
    (metric d).dot X (avg f) = avg (fun n => (metric d).dot X (f n)) := by
  rw [(metric d).flip, dot_avg]
  exact avg_congr fun n => (metric d).flip _ _

theorem mean_difference (f : F → CMatrix d) (X : CMatrix d) :
    avg (fun n => (metric d).dot X (X - f n)) = (metric d).dot X (X - avg f) := by
  simp only [(metric d).sub', avg_sub, avg_const, dot_mean_right]

/-- In the polarized energy the adjoint and forward orientations agree exactly. -/
theorem loss_mean (u : UnitaryMatrix d) (X : CMatrix d) :
    (metric d).dot X (loss u X) =
      avg (fun n : F => (metric d).dot X (X - act (u ^ n.val) X)) := by
  have hinv (g : UnitaryMatrix d) : (metric d).dot X (act g⁻¹ X) = (metric d).dot X (act g X) := by
    rw [← act_adj, (metric d).flip]
  rw [mean_difference (fun n : F => act (u ^ n.val) X), loss, cyclic]
  simp only [(metric d).sub', (metric d).scale', (metric d).add', dot_mean_right, hinv]
  ring

theorem link_line (u v : UnitaryMatrix d) (w : F → UnitaryMatrix d)
    (h : ∀ n : F, hsNorm (act (v * u ^ n.val) X - act (w n) X) ≤ e) :
    Link e ((metric d).dot X (loss u X))
      ((metric d).dot (act v X) (act v X - avg (fun n => act (w n) X))) := by
  rw [loss_mean, ← mean_difference]
  exact link_avg fun n => link_step (u ^ n.val) v (w n) (h n)

end
end MIPStar.Connes.FiveSharp

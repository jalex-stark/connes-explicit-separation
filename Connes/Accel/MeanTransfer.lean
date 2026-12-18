module

public import Connes.Accel.MeanShift

@[expose] public section
/-! The exact array inequalities and the scalar estimates of
FiveSharp.Transport only need averaged links. -/
namespace MIPStar.Connes.Accel
open Crown Crown.Grid ThomGame.Analysis FiveSharp
noncomputable section

variable {d : ℕ} {x y : UnitaryMatrix d} {X : CMatrix d} {v : F → F → F → F → ℝ}
  {e : ℝ}

theorem link_mean_line (u a : UnitaryMatrix d) (w : F → UnitaryMatrix d)
    {t : F → ℝ} (hp : ∀ n, 0 ≤ t n)
    (h : ∀ n : F, hsNorm (act (a * u ^ n.val) X - act (w n) X) ≤ Real.sqrt (t n)) :
    Linked (avg t) ((metric d).dot X (loss u X))
      ((metric d).dot (act a X) (act a X - avg (fun n => act (w n) X))) := by
  rw [loss_mean,← mean_difference]
  exact linked_avg fun n => of_link (link_step (u ^ n.val) a (w n) (h n))
    (Real.sq_sqrt (hp n)).le

namespace MeanShift

variable (p : MeanShift v x y X) (hu : cube (rows v) ≤ e^2)
include p hu

theorem x_line :
    Link e ((metric d).dot X (loss x X))
      ((dot3 (metric d)).dot (lift19 x y X) (lift19 x y X - P (lift19 x y X))) := by
  apply Linked.toLink _ hu
  apply linked_cube
  intro i j k
  simp only [Pi.sub_apply]
  rw [← P_shift]
  exact link_mean_line (X:=X) x (section19 x y i j k)
    (fun n => section19 x y (i+n) j (k-n*j)) (p.pos i j k)
    (fun n => (p.powers n i j k).1)

theorem y_line :
    Link e ((metric d).dot X (loss y X))
      ((dot3 (metric d)).dot (lift19 x y X) (lift19 x y X - Q (lift19 x y X))) := by
  apply Linked.toLink _ hu
  apply linked_cube
  intro i j k
  simp only [Pi.sub_apply]
  rw [← Q_shift]
  exact link_mean_line (X:=X) y (section19 x y i j k)
    (fun n => section19 x y i (j+n) k) (p.pos i j k)
    (fun n => (p.powers n i j k).2)

theorem pair :
    49 / 64 * (metric d).dot X (loss x X + loss y X) ≤
      factor ^ 2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
      6 * 4097 * e ^ 2 := by
  have hm : cube (fun i j k => 4*rows v i j k) ≤ (2*e)^2 := by
    rw [cube_scale 4 (rows v)]
    linarith only [hu]
  have hL := link_lift_cube x y p.both
    (u:=fun i j k => 4*rows v i j k) (fun i j k => by
      rw [mul_pow,Real.sq_sqrt (p.row_pos i j k)]
      norm_num) hm
  have hgrid := array_gap (metric d) (lift19 x y X)
  rw [(dot3 (metric d)).add'] at hgrid
  rw [(metric d).add' X]
  exact pair_transfer (p.x_line hu) (p.y_line hu) hL hgrid

theorem diagonal :
    (metric d).dot (loss x X) (loss x X) ≤
      factor ^ 2 * (metric d).dot X (loss x X) + 3 * 4097 * e ^ 2 :=
  diagonal_transfer (p.x_line hu) (link_lift_cube x y p.residual_x
    (fun i j k => (Real.sq_sqrt (p.row_pos i j k)).le) hu)
    ((P_proj (metric d)).residual (lift19 x y X))

#print axioms pair
#print axioms diagonal
end MeanShift
end
end MIPStar.Connes.Accel

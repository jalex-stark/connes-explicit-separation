import Connes.Phase3Obstruction.FlexGap

/-!
Adapt Accel.GridMean and Accel.MeanTransfer to Skew.Link.
For the two fixed lamps use the symmetric grid inequality.
On the six mixed pairs and three flat pairs use Skew.grids.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid Finset
open Skew (factor Link link_sq link_step)
open FiveSharp (half_form loss_mean mean_difference)
open Accel (MeanShift cube_scale rows)
noncomputable section
set_option maxHeartbeats 780000
variable {d : ℕ} {a b e t : ℝ}

def Linked (t a b : ℝ) : Prop :=
  a ≤ factor*b + 33*t ∧ b ≤ factor*a + 33*t

theorem of_link (h : Link e a b) (u : e^2 ≤ t) : Linked t a b :=
  ⟨by linarith only [h.1,u],by linarith only [h.2,u]⟩

theorem Linked.toLink (h : Linked t a b) (u : t ≤ e^2) : Link e a b :=
  ⟨by linarith only [h.1,u],by linarith only [h.2,u]⟩

theorem linked_avg {f g u : F → ℝ} (h : ∀ i, Linked (u i) (f i) (g i)) :
    Linked (avg u) (avg f) (avg g) := by
  have hl := avg_mono (f:=f) (g:=fun i => factor*g i + 33*u i) fun i => (h i).1
  have hr := avg_mono (f:=g) (g:=fun i => factor*f i + 33*u i) fun i => (h i).2
  simp only [avg_add,avg_mul] at hl hr
  exact ⟨hl,hr⟩

theorem linked_cube {f g : Array19 (CMatrix d)} {u : Array19 ℝ}
    (h : ∀ i j k, Linked (u i j k) a ((metric d).dot (f i j k) (g i j k))) :
    Linked (Accel.cube u) a ((dot3 (metric d)).dot f g) := by
  have w (i j : F) := linked_avg (f:=fun _ => a)
    (g:=fun k => (metric d).dot (f i j k) (g i j k)) (h i j)
  have v (i : F) := linked_avg (f:=fun _ => avg (fun _ => a))
    (g:=fun j => avg fun k => (metric d).dot (f i j k) (g i j k)) (w i)
  have s := linked_avg (f:=fun _ => avg fun _ => avg fun _ => a)
    (g:=fun i => avg fun j => avg fun k => (metric d).dot (f i j k) (g i j k)) v
  simpa only [avg_const] using s

theorem link_lift_cube (x y : UnitaryMatrix d) {X : CMatrix d} {R : Array19 (CMatrix d)}
    {u : Array19 ℝ} {q : Array19 ℝ}
    (h : ∀ i j k, hsNorm (lift19 x y X i j k - R i j k) ≤ q i j k)
    (hq : ∀ i j k, (q i j k)^2 ≤ u i j k)
    (hu : Accel.cube u ≤ e^2) :
    Link e ((metric d).dot X X) ((dot3 (metric d)).dot R R) := by
  apply Linked.toLink _ hu
  apply linked_cube
  intro i j k
  simpa only [lift19,act_dot] using of_link (link_sq (h i j k)) (hq i j k)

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

namespace Transfer

variable (p : MeanShift v x y X) (hu : Accel.cube (rows v) ≤ e^2)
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

theorem three :
    let A := (metric d).dot X (loss x X)
    let B := (metric d).dot X (loss y X)
    let L := (metric d).dot (loss x X + loss y X) (loss x X + loss y X)
    let W := (dot3 (metric d)).dot (Skew.off x y X) (Skew.off x y X)
    (49/64*A + 49/64*B ≤ factor^2*L + 202*e^2) ∧
    (5/6*A + 2/3*B ≤ factor^2*L + 202*e^2) ∧
    (63/64*A + 63/64*B ≤ factor^2*L + 202*e^2 + 5*W) := by
  have hm : Accel.cube (fun i j k => 4*rows v i j k) ≤ (2*e)^2 := by
    rw [cube_scale 4 (rows v)]
    linarith only [hu]
  have w := (link_lift_cube x y p.both
    (u:=fun i j k => 4*rows v i j k) (fun i j k => by
      rw [mul_pow,Real.sq_sqrt (p.row_pos i j k)]
      norm_num) hm).2
  have a := array_gap (metric d) (lift19 x y X)
  rw [(dot3 (metric d)).add'] at a
  have l := (x_line p hu).1
  have r := (y_line p hu).1
  obtain ⟨u,b⟩ := Skew.grids (metric d) (lift19 x y X)
  have t := (dot3 (metric d)).pos (Skew.off x y X)
  dsimp only [Skew.off] at t ⊢
  unfold factor at l r w ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [l,r,w,a,sq_nonneg e]
  · linarith only [l,r,w,u,sq_nonneg e]
  · linarith only [l,r,w,t,b,sq_nonneg e]

#print axioms three
end Transfer

end
end MIPStar.Connes.Phase3Obstruction.Central

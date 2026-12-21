import Connes.Phase3Obstruction.FlexLines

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

variable {d : ℕ} {x y : UnitaryMatrix d} {X : CMatrix d} {v : F → F → F → F → ℝ}
  {e : ℝ}

namespace Transfer

variable (p : MeanShift v x y X) (hu : Accel.cube (rows v) ≤ e^2)
include p hu

end Transfer

end
end MIPStar.Connes.Phase3Obstruction.Central

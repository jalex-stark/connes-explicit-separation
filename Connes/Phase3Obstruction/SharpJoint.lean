import Connes.Phase3Obstruction.SharpLinks
import Connes.Phase3Obstruction.JointInterface

/-! Apply SharpLinks to the residual and ticket prices of GroupResidual
and JointLines. The underlying linear prices are unchanged. -/
namespace MIPStar.Connes.Phase3Obstruction.Sharp
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open Positive (remainder residualJoint ticket conjugation)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 880000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X : CMatrix d}

theorem liftJoint (B : Base d) (a b : Fin 5) (hp : 0 ≤ X) (hu : X ≤ 1) :
    let x := B.H a
    let y := B.H b
    let R := remainder x y X
    let W := loss x X + loss y X
    (dot3 (metric d)).dot R R ≤ factor * (metric d).dot W W + 130 * panel B a b X := by
  intro x y R W
  let c := fun i j k => 2 * avg (fun n => lane B a b i j k n X)
  have h (i j k : F) : Linked (c i j k) ((metric d).dot W W)
      ((metric d).dot (R i j k) (R i j k)) := by
    have t := link_sq (show hsNorm (lift19 x y W i j k - R i j k) ≤
        hsNorm (lift19 x y W i j k - R i j k) from le_rfl)
    have g := of_link t (residualJoint B a b i j k hp hu)
    simpa only [lift19,act_dot] using g
  have u := (linked_cube h).2
  have e : Accel.cube c = 2 * panel B a b X := by
    simp only [Accel.cube,c,eval_panel,avg_mul]
  rw [e] at u
  linarith only [u]

theorem lineStep (u v w : UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Linked (price (v*u) w X) ((metric d).dot X (X - act u X))
      ((metric d).dot (act v X) (act v X - act w X)) := by
  have h := linkStep u v w (show hsNorm (act (v*u) X - act w X) ≤
      hsNorm (act (v*u) X - act w X) from le_rfl)
  have z := conjugation (v*u) w hp hu
  constructor <;> linarith only [h.1,h.2,z]

theorem lineJoint (u v : UnitaryMatrix d) (w : F → UnitaryMatrix d)
    (hp : 0 ≤ X) (hu : X ≤ 1) :
    Linked (avg fun n => price (v*u^n.val) (w n) X)
      ((metric d).dot X (loss u X))
      ((metric d).dot (act v X) (act v X - avg (fun n => act (w n) X))) := by
  rw [loss_mean,←mean_difference]
  exact linked_avg fun n => lineStep _ _ _ hp hu

variable (B : Base d) (a b : Fin 5)
theorem firstTicket (hp : 0 ≤ X) (hu : X ≤ 1) :
    let f := lift19 (B.H a) (B.H b) X
    Linked (ticket B a b 0 X) ((metric d).dot X (loss (B.H a) X))
      ((dot3 (metric d)).dot f (f - P f)) := by
  intro f
  apply linked_cube
  intro i j k
  simp only [Pi.sub_apply]
  rw [←P_shift]
  exact lineJoint (B.H a) (section19 (B.H a) (B.H b) i j k)
    (fun n => section19 (B.H a) (B.H b) (i+n) j (k-n*j)) hp hu

theorem secondTicket (hp : 0 ≤ X) (hu : X ≤ 1) :
    let f := lift19 (B.H a) (B.H b) X
    Linked (ticket B a b 1 X) ((metric d).dot X (loss (B.H b) X))
      ((dot3 (metric d)).dot f (f - Q f)) := by
  intro f
  apply linked_cube
  intro i j k
  simp only [Pi.sub_apply]
  rw [←Q_shift]
  exact lineJoint (B.H b) (section19 (B.H a) (B.H b) i j k)
    (fun n => section19 (B.H a) (B.H b) i (j+n) k) hp hu

#print axioms firstTicket
#print axioms secondTicket
end
end MIPStar.Connes.Phase3Obstruction.Sharp

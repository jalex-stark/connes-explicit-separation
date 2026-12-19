import Connes.Phase3Obstruction.GroupResidual

/-! Retain the individual forward charges in the two line links.
Their sum is bounded by the aggregate price already paid for the
four translated terms in GroupResidual. -/
namespace MIPStar.Connes.Phase3Obstruction.Positive
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 840000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X : CMatrix d}

theorem lineStep (u v w : UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Central.Linked (price (v*u) w X) ((metric d).dot X (X - act u X))
      ((metric d).dot (act v X) (act v X - act w X)) := by
  have h := linkStep u v w (show hsNorm (act (v*u) X - act w X) ≤
      hsNorm (act (v*u) X - act w X) from le_rfl)
  have z := conjugation (v*u) w hp hu
  constructor <;> linarith only [h.1,h.2,z]

theorem lineJoint (u v : UnitaryMatrix d) (w : F → UnitaryMatrix d)
    (hp : 0 ≤ X) (hu : X ≤ 1) :
    Central.Linked (avg fun n => price (v*u^n.val) (w n) X)
      ((metric d).dot X (loss u X))
      ((metric d).dot (act v X) (act v X - avg (fun n => act (w n) X))) := by
  rw [loss_mean,←mean_difference]
  exact Central.linked_avg fun n => lineStep _ _ _ hp hu

variable (B : Base d) (a b : Fin 5)
def ticket (t : Fin 4) (X : CMatrix d) := avg fun i => avg fun j => avg fun k => avg fun n =>
  probe (shiftTest B (a,b,t,n,i,j,k)) X

theorem ticketPos (hp : 0 ≤ X) (t : Fin 4) : 0 ≤ ticket B a b t X :=
  mean_pos fun _ => mean_pos fun _ => mean_pos fun _ => mean_pos fun _ => probe_pos _ hp

theorem ticketSum (hp : 0 ≤ X) : ticket B a b 0 X + ticket B a b 1 X ≤ panel B a b X := by
  have e : panel B a b X = ticket B a b 0 X +
      (ticket B a b 1 X + (ticket B a b 2 X + ticket B a b 3 X)) := by
    rw [eval_panel]
    simp only [lane,LinearMap.add_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,
      add_zero,avg_add,ticket]
    rfl
  linarith only [e,ticketPos B a b hp 2,ticketPos B a b hp 3]

theorem firstTicket (hp : 0 ≤ X) (hu : X ≤ 1) :
    let f := lift19 (B.H a) (B.H b) X
    Central.Linked (ticket B a b 0 X) ((metric d).dot X (loss (B.H a) X))
      ((dot3 (metric d)).dot f (f - P f)) := by
  intro f
  apply Central.linked_cube
  intro i j k
  simp only [Pi.sub_apply]
  rw [←P_shift]
  exact lineJoint (B.H a) (section19 (B.H a) (B.H b) i j k)
    (fun n => section19 (B.H a) (B.H b) (i+n) j (k-n*j)) hp hu

theorem secondTicket (hp : 0 ≤ X) (hu : X ≤ 1) :
    let f := lift19 (B.H a) (B.H b) X
    Central.Linked (ticket B a b 1 X) ((metric d).dot X (loss (B.H b) X))
      ((dot3 (metric d)).dot f (f - Q f)) := by
  intro f
  apply Central.linked_cube
  intro i j k
  simp only [Pi.sub_apply]
  rw [←Q_shift]
  exact lineJoint (B.H b) (section19 (B.H a) (B.H b) i j k)
    (fun n => section19 (B.H a) (B.H b) i (j+n) k) hp hu

#print axioms firstTicket
#print axioms secondTicket
end
end MIPStar.Connes.Phase3Obstruction.Positive

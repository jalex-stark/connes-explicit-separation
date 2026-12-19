import Connes.Phase3Gap.TidalReturning

/-! Directly transported relations for the threefold rotation.
The estimates use separate costs for the letters on the right. -/
namespace MIPStar.Connes.Phase3Gap.Tidal
open Square Crest
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
  (m : ∀ i, Moves Z η (LaneSaber.fee i) (X i) (Y i))
  (h : RillSaber.Inputs (Bound Z η) X (-1))
include m h
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

theorem edge_cr : Bound Z η 0
    (((X 1) ^ 4)) (((X 1) ^ 4)) := by
  exact Bound.same Z η ((X 1) ^ 4)

#print axioms edge_cr

theorem edge_pb : Bound Z η 362
    ((X 3)) ((X 8)⁻¹ * (X 0)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_pqb m h).left ((X 8)⁻¹)).right (m 8))

theorem edge_wbRB : Bound Z η 4386
    ((X 0)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) ((X 0)⁻¹ * (X 1) * (X 1) * (X 1) * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cq m h).left ((X 0)⁻¹))

theorem edge_wbRL : Bound Z η 14456
    ((X 0)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_ca m h).symm.left ((X 0)⁻¹)).right (m 0).inv)

theorem edge_wbRA : Bound Z η 14540
    ((X 0)⁻¹ * (X 1) * (X 1) * (X 1) * (X 8)) ((X 1) * (X 1) * (X 1) * (X 0)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wbRL m h).right (m 8))

theorem edge_wbR : Bound Z η 18926
    ((X 0)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 0)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wbRB m h).trans (edge_wbRA m h))

theorem edge_wbB : Bound Z η 18926
    ((X 8)⁻¹ * (X 0)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) ((X 8)⁻¹ * (X 1) * (X 1) * (X 1) * (X 0)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wbR m h).left ((X 8)⁻¹))

theorem edge_wbL : Bound Z η 4470
    ((X 8)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 8)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_cq m h).symm.left ((X 8)⁻¹)).right (m 8).inv)

theorem edge_wbA : Bound Z η 4610
    ((X 8)⁻¹ * (X 1) * (X 1) * (X 1) * (X 0)⁻¹ * (X 8)) ((X 1) * (X 1) * (X 1) * (X 8)⁻¹ * (X 0)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wbL m h).right ((m 0).inv.mul (m 8)))

theorem edge_wb : Bound Z η 23536
    ((X 8)⁻¹ * (X 0)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 8)⁻¹ * (X 0)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wbB m h).trans (edge_wbA m h))

theorem edge_placed119 : Bound Z η 872
    ((X 3) * (X 1) * (X 1) * (X 1)) ((X 8)⁻¹ * (X 0)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pb m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed120 : Bound Z η 362
    ((X 1) * (X 1) * (X 1) * (X 8)⁻¹ * (X 0)⁻¹ * (X 8)) ((X 1) * (X 1) * (X 1) * (X 3)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pb m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_vb : Bound Z η 24770
    ((X 3) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 3)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed119 m h).trans (edge_wb m h)).trans (edge_placed120 m h))

#print axioms edge_vb

theorem edge_pp : Bound Z η 358
    ((X 7)) ((X 8)⁻¹ * (X 6)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_pqp m h).left ((X 8)⁻¹)).right (m 8))

theorem edge_wpRB : Bound Z η 4386
    ((X 6)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) ((X 6)⁻¹ * (X 1) * (X 1) * (X 1) * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cq m h).left ((X 6)⁻¹))

theorem edge_wpRL : Bound Z η 53316
    ((X 6)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 6)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_cu m h).symm.left ((X 6)⁻¹)).right (m 6).inv)

theorem edge_wpRA : Bound Z η 53400
    ((X 6)⁻¹ * (X 1) * (X 1) * (X 1) * (X 8)) ((X 1) * (X 1) * (X 1) * (X 6)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wpRL m h).right (m 8))

theorem edge_wpR : Bound Z η 57786
    ((X 6)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 6)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wpRB m h).trans (edge_wpRA m h))

theorem edge_wpB : Bound Z η 57786
    ((X 8)⁻¹ * (X 6)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) ((X 8)⁻¹ * (X 1) * (X 1) * (X 1) * (X 6)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wpR m h).left ((X 8)⁻¹))

theorem edge_wpL : Bound Z η 4470
    ((X 8)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 8)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_cq m h).symm.left ((X 8)⁻¹)).right (m 8).inv)

theorem edge_wpA : Bound Z η 4620
    ((X 8)⁻¹ * (X 1) * (X 1) * (X 1) * (X 6)⁻¹ * (X 8)) ((X 1) * (X 1) * (X 1) * (X 8)⁻¹ * (X 6)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wpL m h).right ((m 6).inv.mul (m 8)))

theorem edge_wp : Bound Z η 62406
    ((X 8)⁻¹ * (X 6)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 8)⁻¹ * (X 6)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wpB m h).trans (edge_wpA m h))

theorem edge_placed131 : Bound Z η 868
    ((X 7) * (X 1) * (X 1) * (X 1)) ((X 8)⁻¹ * (X 6)⁻¹ * (X 8) * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pp m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed132 : Bound Z η 358
    ((X 1) * (X 1) * (X 1) * (X 8)⁻¹ * (X 6)⁻¹ * (X 8)) ((X 1) * (X 1) * (X 1) * (X 7)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pp m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_vp : Bound Z η 63632
    ((X 7) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 7)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed131 m h).trans (edge_wp m h)).trans (edge_placed132 m h))

#print axioms edge_vp

theorem edge_pg : Bound Z η 270
    ((X 18)) ((X 0) * (X 4) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c10.right (m 18)).symm

theorem edge_wgRR : Bound Z η 14456
    ((X 0)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_ca m h).symm.left ((X 0)⁻¹)).right (m 0).inv)

theorem edge_wgRB : Bound Z η 14456
    ((X 4) * (X 0)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 4) * (X 1) * (X 1) * (X 1) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wgRR m h).left ((X 4)))

theorem edge_wgRA : Bound Z η 222870
    ((X 4) * (X 1) * (X 1) * (X 1) * (X 0)⁻¹) ((X 1) * (X 1) * (X 1) * (X 4) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cc m h).right (m 0).inv)

theorem edge_wgR : Bound Z η 237326
    ((X 4) * (X 0)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 4) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wgRB m h).trans (edge_wgRA m h))

theorem edge_wgB : Bound Z η 237326
    ((X 0) * (X 4) * (X 0)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 0) * (X 1) * (X 1) * (X 1) * (X 4) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wgR m h).left ((X 0)))

theorem edge_wgA : Bound Z η 14522
    ((X 0) * (X 1) * (X 1) * (X 1) * (X 4) * (X 0)⁻¹) ((X 1) * (X 1) * (X 1) * (X 0) * (X 4) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_ca m h).right ((m 4).mul (m 0).inv))

theorem edge_wg : Bound Z η 251848
    ((X 0) * (X 4) * (X 0)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 0) * (X 4) * (X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wgB m h).trans (edge_wgA m h))

theorem edge_placed142 : Bound Z η 780
    ((X 18) * (X 1) * (X 1) * (X 1)) ((X 0) * (X 4) * (X 0)⁻¹ * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pg m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed143 : Bound Z η 270
    ((X 1) * (X 1) * (X 1) * (X 0) * (X 4) * (X 0)⁻¹) ((X 1) * (X 1) * (X 1) * (X 18)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pg m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_vg : Bound Z η 252898
    ((X 18) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 18)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed142 m h).trans (edge_wg m h)).trans (edge_placed143 m h))

#print axioms edge_vg

theorem edge_ph : Bound Z η 281
    ((X 11)⁻¹ * (X 4)) ((X 18)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c28.right (m 18))

theorem edge_phinv : Bound Z η 367
    ((X 18)⁻¹) ((X 4)⁻¹ * (X 11)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_ph m h).symm.inv (m 18))

theorem edge_pm : Bound Z η 367
    ((X 11)) ((X 4) * (X 18)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_phinv m h).symm.left ((X 4)))

theorem edge_wmR : Bound Z η 252984
    ((X 18)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 18)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_vg m h).symm.left ((X 18)⁻¹)).right (m 18).inv)

theorem edge_wmB : Bound Z η 252984
    ((X 4) * (X 18)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 4) * (X 1) * (X 1) * (X 1) * (X 18)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wmR m h).left ((X 4)))

theorem edge_wmA : Bound Z η 222900
    ((X 4) * (X 1) * (X 1) * (X 1) * (X 18)⁻¹) ((X 1) * (X 1) * (X 1) * (X 4) * (X 18)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cc m h).right (m 18).inv)

theorem edge_wm : Bound Z η 475884
    ((X 4) * (X 18)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 4) * (X 18)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wmB m h).trans (edge_wmA m h))

theorem edge_placed152 : Bound Z η 877
    ((X 11) * (X 1) * (X 1) * (X 1)) ((X 4) * (X 18)⁻¹ * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pm m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed153 : Bound Z η 367
    ((X 1) * (X 1) * (X 1) * (X 4) * (X 18)⁻¹) ((X 1) * (X 1) * (X 1) * (X 11)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pm m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_vm : Bound Z η 477128
    ((X 11) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 11)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed152 m h).trans (edge_wm m h)).trans (edge_placed153 m h))

#print axioms edge_vm

theorem edge_coinv : Bound Z η 66745
    ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 10)⁻¹) ((X 10)⁻¹ * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cn m h).inv ((((m 10).mul (m 1)).mul (m 1)).mul (m 1)))

theorem edge_co : Bound Z η 66745
    ((X 10)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 10)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (edge_coinv m h).symm

theorem edge_cm2 : Bound Z η 477638
    ((X 11) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 11)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_vm m h).symm.left ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹)).right (((m 1).inv.mul (m 1).inv).mul (m 1).inv))

theorem edge_cn4 : Bound Z η 66689
    ((X 10) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) ((X 1) * (X 1) * (X 1) * (X 10)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_cn m h).symm.left ((X 1) * (X 1) * (X 1))).right (((m 1).inv.mul (m 1).inv).mul (m 1).inv))

theorem edge_nu : Bound Z η 66745
    ((X 10) * (X 11) * (X 10)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 10) * (X 11) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 10)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_co m h).left ((X 10) * (X 11)))

theorem edge_mu : Bound Z η 477694
    ((X 10) * (X 11) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 10)⁻¹) ((X 10) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 11) * (X 10)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_cm2 m h).left ((X 10))).right (m 10).inv)

theorem edge_pu : Bound Z η 66843
    ((X 10) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 11) * (X 10)⁻¹) ((X 1) * (X 1) * (X 1) * (X 10) * (X 11) * (X 10)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cn4 m h).right ((m 11).mul (m 10).inv))

theorem edge_nhn : Bound Z η 611282
    ((X 10) * (X 11) * (X 10)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 10) * (X 11) * (X 10)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_nu m h).trans (edge_mu m h)).trans (edge_pu m h))

theorem edge_phh : Bound Z η 324
    ((X 12)) ((X 10) * (X 11) * (X 10)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c14.right (m 12)).symm

theorem edge_placed164 : Bound Z η 834
    ((X 12) * (X 1) * (X 1) * (X 1)) ((X 10) * (X 11) * (X 10)⁻¹ * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_phh m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed165 : Bound Z η 324
    ((X 1) * (X 1) * (X 1) * (X 10) * (X 11) * (X 10)⁻¹) ((X 1) * (X 1) * (X 1) * (X 12)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_phh m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_ch : Bound Z η 612440
    ((X 12) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 12)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed164 m h).trans (edge_nhn m h)).trans (edge_placed165 m h))

#print axioms edge_ch

theorem edge_phH : Bound Z η 286
    ((X 14) * (X 11)) ((X 12)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c24.right (m 12).inv)

theorem edge_pjj : Bound Z η 384
    ((X 14)) ((X 12)⁻¹ * (X 11)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_phH m h).right (m 11).inv)

theorem edge_wjR : Bound Z η 477226
    ((X 11)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 11)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_vm m h).symm.left ((X 11)⁻¹)).right (m 11).inv)

theorem edge_wjB : Bound Z η 477226
    ((X 12)⁻¹ * (X 11)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 12)⁻¹ * (X 1) * (X 1) * (X 1) * (X 11)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wjR m h).left ((X 12)⁻¹))

theorem edge_wjL : Bound Z η 612552
    ((X 12)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 12)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_ch m h).symm.left ((X 12)⁻¹)).right (m 12).inv)

theorem edge_wjA : Bound Z η 612650
    ((X 12)⁻¹ * (X 1) * (X 1) * (X 1) * (X 11)⁻¹) ((X 1) * (X 1) * (X 1) * (X 12)⁻¹ * (X 11)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wjL m h).right (m 11).inv)

theorem edge_wj : Bound Z η 1089876
    ((X 12)⁻¹ * (X 11)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 12)⁻¹ * (X 11)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wjB m h).trans (edge_wjA m h))

theorem edge_placed174 : Bound Z η 894
    ((X 14) * (X 1) * (X 1) * (X 1)) ((X 12)⁻¹ * (X 11)⁻¹ * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pjj m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed175 : Bound Z η 384
    ((X 1) * (X 1) * (X 1) * (X 12)⁻¹ * (X 11)⁻¹) ((X 1) * (X 1) * (X 1) * (X 14)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pjj m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_vj : Bound Z η 1091154
    ((X 14) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 14)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed174 m h).trans (edge_wj m h)).trans (edge_placed175 m h))

#print axioms edge_vj

theorem edge_pf : Bound Z η 641
    ((X 15)) ((X 13)⁻¹ * (X 9) * (X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c26.right (m 15)).symm

theorem edge_wfRB : Bound Z η 392820
    ((X 9) * (X 13) * (X 1) * (X 1) * (X 1)) ((X 9) * (X 1) * (X 1) * (X 1) * (X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cl m h).left ((X 9)))

theorem edge_wfRA : Bound Z η 54800
    ((X 9) * (X 1) * (X 1) * (X 1) * (X 13)) ((X 1) * (X 1) * (X 1) * (X 9) * (X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cz m h).right (m 13))

theorem edge_wfR : Bound Z η 447620
    ((X 9) * (X 13) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 9) * (X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wfRB m h).trans (edge_wfRA m h))

theorem edge_wfB : Bound Z η 447620
    ((X 13)⁻¹ * (X 9) * (X 13) * (X 1) * (X 1) * (X 1)) ((X 13)⁻¹ * (X 1) * (X 1) * (X 1) * (X 9) * (X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wfR m h).left ((X 13)⁻¹))

theorem edge_wfL : Bound Z η 392954
    ((X 13)⁻¹ * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 13)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_cl m h).symm.left ((X 13)⁻¹)).right (m 13).inv)

theorem edge_wfA : Bound Z η 393144
    ((X 13)⁻¹ * (X 1) * (X 1) * (X 1) * (X 9) * (X 13)) ((X 1) * (X 1) * (X 1) * (X 13)⁻¹ * (X 9) * (X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wfL m h).right ((m 9).mul (m 13)))

theorem edge_wf : Bound Z η 840764
    ((X 13)⁻¹ * (X 9) * (X 13) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 13)⁻¹ * (X 9) * (X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wfB m h).trans (edge_wfA m h))

theorem edge_placed185 : Bound Z η 1151
    ((X 15) * (X 1) * (X 1) * (X 1)) ((X 13)⁻¹ * (X 9) * (X 13) * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pf m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed186 : Bound Z η 641
    ((X 1) * (X 1) * (X 1) * (X 13)⁻¹ * (X 9) * (X 13)) ((X 1) * (X 1) * (X 1) * (X 15)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pf m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_vf : Bound Z η 842556
    ((X 15) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 15)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed185 m h).trans (edge_wf m h)).trans (edge_placed186 m h))

#print axioms edge_vf

theorem edge_px : Bound Z η 236
    ((X 19)) ((X 6) * (X 7)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c29.right (m 19)).symm

theorem edge_wxB : Bound Z η 63632
    ((X 6) * (X 7) * (X 1) * (X 1) * (X 1)) ((X 6) * (X 1) * (X 1) * (X 1) * (X 7)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_vp m h).left ((X 6)))

theorem edge_wxA : Bound Z η 53306
    ((X 6) * (X 1) * (X 1) * (X 1) * (X 7)) ((X 1) * (X 1) * (X 1) * (X 6) * (X 7)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cu m h).right (m 7))

theorem edge_wx : Bound Z η 116938
    ((X 6) * (X 7) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 6) * (X 7)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wxB m h).trans (edge_wxA m h))

theorem edge_placed192 : Bound Z η 746
    ((X 19) * (X 1) * (X 1) * (X 1)) ((X 6) * (X 7) * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_px m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed193 : Bound Z η 236
    ((X 1) * (X 1) * (X 1) * (X 6) * (X 7)) ((X 1) * (X 1) * (X 1) * (X 19)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_px m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_vx : Bound Z η 117920
    ((X 19) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 19)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed192 m h).trans (edge_wx m h)).trans (edge_placed193 m h))

#print axioms edge_vx

theorem edge_wiRB : Bound Z η 14400
    ((X 0) * (X 0) * (X 1) * (X 1) * (X 1)) ((X 0) * (X 1) * (X 1) * (X 1) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_ca m h).left ((X 0)))

theorem edge_wiRA : Bound Z η 14456
    ((X 0) * (X 1) * (X 1) * (X 1) * (X 0)) ((X 1) * (X 1) * (X 1) * (X 0) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_ca m h).right (m 0))

theorem edge_wiR : Bound Z η 28856
    ((X 0) * (X 0) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 0) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wiRB m h).trans (edge_wiRA m h))

theorem edge_wiB : Bound Z η 28856
    ((X 0) * (X 0) * (X 0) * (X 1) * (X 1) * (X 1)) ((X 0) * (X 1) * (X 1) * (X 1) * (X 0) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wiR m h).left ((X 0)))

theorem edge_wiA : Bound Z η 14512
    ((X 0) * (X 1) * (X 1) * (X 1) * (X 0) * (X 0)) ((X 1) * (X 1) * (X 1) * (X 0) * (X 0) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_ca m h).right ((m 0).mul (m 0)))

theorem edge_wi : Bound Z η 43368
    ((X 0) * (X 0) * (X 0) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 0) * (X 0) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_wiB m h).trans (edge_wiA m h))

theorem edge_placed201 : Bound Z η 1029
    ((X 17) * (X 1) * (X 1) * (X 1)) ((X 0) * (X 0) * (X 0) * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pii m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed202 : Bound Z η 519
    ((X 1) * (X 1) * (X 1) * (X 0) * (X 0) * (X 0)) ((X 1) * (X 1) * (X 1) * (X 17)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pii m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_vi : Bound Z η 44916
    ((X 17) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 17)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed201 m h).trans (edge_wi m h)).trans (edge_placed202 m h))

#print axioms edge_vi

end
end MIPStar.Connes.Phase3Gap.Tidal

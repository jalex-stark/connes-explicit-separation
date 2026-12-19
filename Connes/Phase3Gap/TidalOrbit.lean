import Connes.Phase3Gap.TidalRoots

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

theorem edge_ptp : Bound Z η 483
    ((X 8) * (X 2) * (X 8)⁻¹) ((X 7)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c19.right (m 7).inv)

theorem edge_pqp : Bound Z η 274
    ((X 8) * (X 7) * (X 8)⁻¹) ((X 6)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c15.right (m 6).inv)

theorem edge_placed45 : Bound Z η 903
    ((X 1) * (X 2) * (X 1)⁻¹) ((X 8) * (X 8) * (X 2) * (X 1)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pq m h).right ((m 2).mul (m 1).inv))

theorem edge_prt1 : Bound Z η 903
    ((X 1) * (X 2) * (X 1)⁻¹) ((X 8) * (X 8) * (X 2) * (X 1)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (edge_placed45 m h)

theorem edge_pqq : Bound Z η 717
    ((X 8)⁻¹ * (X 8)⁻¹) ((X 1)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pq m h).symm.inv ((m 8).mul (m 8)))

theorem edge_placed48 : Bound Z η 717
    ((X 8) * (X 8) * (X 2) * (X 1)⁻¹) ((X 8) * (X 8) * (X 2) * (X 8)⁻¹ * (X 8)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pqq m h).symm.left ((X 8) * (X 8) * (X 2)))

theorem edge_prt2 : Bound Z η 717
    ((X 8) * (X 8) * (X 2) * (X 1)⁻¹) ((X 8) * (X 8) * (X 2) * (X 8)⁻¹ * (X 8)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (edge_placed48 m h)

theorem edge_prt3 : Bound Z η 567
    ((X 8) * (X 8) * (X 2) * (X 8)⁻¹ * (X 8)⁻¹) ((X 8) * (X 7)⁻¹ * (X 8)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_ptp m h).left ((X 8))).right (m 8).inv)

theorem edge_prt4 : Bound Z η 340
    ((X 6)) ((X 8) * (X 7)⁻¹ * (X 8)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pqp m h).symm.inv (m 6).inv)

theorem edge_prt : Bound Z η 2527
    ((X 1) * (X 2) * (X 1)⁻¹) ((X 6)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((((edge_prt1 m h).trans (edge_prt2 m h)).trans (edge_prt3 m h)).trans (edge_prt4 m h).symm)

theorem edge_cua : Bound Z η 346
    ((X 6) * (X 0)) ((X 0) * (X 6)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c16.right ((m 0).mul (m 6)))

theorem edge_cua19 : Bound Z η 7638
    ((X 6) * ((X 0) ^ 19)) (((X 0) ^ 19) * (X 6)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (march (edge_cua m h) (m 0) 19)

theorem edge_placed55 : Bound Z η 22773
    ((X 6) * (X 1) * (X 1) * (X 1)) ((X 6) * ((X 0) ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pav m h).symm.left ((X 6)))

theorem edge_placed56 : Bound Z η 22839
    (((X 0) ^ 19) * (X 6)) ((X 1) * (X 1) * (X 1) * (X 6)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pav m h).symm.symm.right (m 6))

theorem edge_cu : Bound Z η 53250
    ((X 6) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 6)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed55 m h).trans (edge_cua19 m h)).trans (edge_placed56 m h))

#print axioms edge_cu

theorem edge_placed58 : Bound Z η 3037
    ((X 1) * (X 2) * (X 1) * (X 1)) ((X 6) * (X 1) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_prt m h).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed59 : Bound Z η 2527
    ((X 1) * (X 1) * (X 1) * (X 6)) (((X 1) ^ 4) * (X 2) * (X 1)⁻¹) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_prt m h).symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_ctr : Bound Z η 58814
    ((X 1) * (X 2) * (X 1) * (X 1)) (((X 1) ^ 4) * (X 2) * (X 1)⁻¹) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed58 m h).trans (edge_cu m h)).trans (edge_placed59 m h))

theorem edge_ct : Bound Z η 58984
    ((X 2) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 2)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_ctr m h).left ((X 1)⁻¹)).right (m 1))

#print axioms edge_ct

theorem edge_pqb : Bound Z η 278
    ((X 8) * (X 3) * (X 8)⁻¹) ((X 0)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c5.right (m 0).inv)

theorem edge_pqb19 : Bound Z η 6346
    ((X 8) * ((X 3) ^ 19) * (X 8)⁻¹) (((X 0)⁻¹ ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatConj (edge_pqb m h) (m 0).inv 19)

theorem edge_pavinv : Bound Z η 23283
    ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) (((X 0)⁻¹ ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pav m h).symm.inv (((m 1).mul (m 1)).mul (m 1)))

theorem edge_cqinv : Bound Z η 4980
    ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 8)⁻¹) ((X 8)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cq m h).inv ((((m 8).mul (m 1)).mul (m 1)).mul (m 1)))

theorem edge_cqr : Bound Z η 5064
    ((X 8) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_cqinv m h).left ((X 8))).right (m 8))

theorem edge_cqrinv : Bound Z η 5148
    ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) ((X 8) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 8)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cqr m h).symm.right (m 8).inv)

theorem edge_pbv : Bound Z η 34861
    (((X 3) ^ 19)) ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((((edge_pqb19 m h).trans (edge_pavinv m h).symm).trans (edge_cqrinv m h)).left ((X 8)⁻¹)).right (m 8))

theorem edge_pnb : Bound Z η 361
    ((X 10) * (X 3) * (X 10)⁻¹) ((X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c0.right (m 0))

theorem edge_nv1 : Bound Z η 34917
    ((X 10) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 10)⁻¹) ((X 10) * ((X 3) ^ 19) * (X 10)⁻¹) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_pbv m h).symm.left ((X 10))).right (m 10).inv)

theorem edge_pnb19 : Bound Z η 7923
    ((X 10) * ((X 3) ^ 19) * (X 10)⁻¹) (((X 0) ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatConj (edge_pnb m h) (m 0) 19)

theorem edge_pnn : Bound Z η 65613
    ((X 10) * (X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 10)⁻¹) ((X 1) * (X 1) * (X 1)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_nv1 m h).trans (edge_pnb19 m h)).trans (edge_pav m h))

theorem edge_cnfirst : Bound Z η 66123
    ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) ((X 10) * (X 1) * (X 1) * (X 1) * (X 10)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pnn m h).symm.inv (((m 1).mul (m 1)).mul (m 1)))

theorem edge_cn : Bound Z η 66179
    ((X 10) * (X 1) * (X 1) * (X 1)) ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹ * (X 10)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cnfirst m h).symm.right (m 10))

#print axioms edge_cn

end
end MIPStar.Connes.Phase3Gap.Tidal

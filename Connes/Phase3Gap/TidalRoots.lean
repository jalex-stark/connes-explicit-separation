import Connes.Phase3Gap.TidalLift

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

theorem edge_pa : Bound Z η 397
    ((X 0)) ((X 16) * (X 16) * (X 16)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c7.right (m 0)).symm

theorem edge_pii : Bound Z η 519
    ((X 17)) ((X 0) * (X 0) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c8.right (m 17)).symm

theorem edge_pr : Bound Z η 548
    ((X 1)) ((X 17) * (X 16) * (X 17)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c9.right (m 1)).symm

theorem edge_paaa : Bound Z η 1359
    (((X 16) ^ 9)) ((X 0) * (X 0) * (X 0)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatRight (edge_pa m h).symm (m 0) 3)

theorem edge_pi : Bound Z η 1878
    ((X 17)) (((X 16) ^ 9)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pii m h).trans (edge_paaa m h).symm)

theorem edge_placed5 : Bound Z η 1934
    ((X 17) * (X 16)) (((X 16) ^ 10)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pi m h).right (m 16))

theorem edge_prot : Bound Z η 4552
    ((X 1)) (((X 16) ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pr m h).trans ((edge_placed5 m h).mul (edge_pi m h) (m 17)))

theorem edge_pv : Bound Z η 14166
    (((X 16) ^ 57)) ((X 1) * (X 1) * (X 1)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatRight (edge_prot m h).symm (m 1) 3)

theorem edge_pa19 : Bound Z η 8607
    (((X 16) ^ 57)) (((X 0) ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatRight (edge_pa m h).symm (m 0) 19)

theorem edge_pav : Bound Z η 22773
    (((X 0) ^ 19)) ((X 1) * (X 1) * (X 1)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pa19 m h).symm.trans (edge_pv m h).symm.symm)

theorem edge_pq : Bound Z η 549
    ((X 1)) ((X 8) * (X 8)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c17.right (m 1)).symm

theorem edge_pq6 : Bound Z η 2151
    ((X 1) * (X 1) * (X 1)) (((X 8) ^ 6)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatRight (edge_pq m h) ((m 8).mul (m 8)) 3)

theorem edge_placed12 : Bound Z η 2151
    ((X 8) * (X 1) * (X 1) * (X 1)) (((X 8) ^ 7)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pq6 m h).left ((X 8)))

theorem edge_placed13 : Bound Z η 2235
    (((X 8) ^ 7)) ((X 1) * (X 1) * (X 1) * (X 8)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pq6 m h).symm.right (m 8))

theorem edge_cq : Bound Z η 4386
    ((X 8) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 8)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_placed12 m h).trans (edge_placed13 m h))

#print axioms edge_cq

theorem edge_czs : Bound Z η 412
    ((X 9) * (X 16)) ((X 16) * (X 9)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c3.right ((m 16).mul (m 9)))

theorem edge_czp : Bound Z η 8892
    ((X 9) * ((X 16) ^ 19)) (((X 16) ^ 19) * (X 9)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (march (edge_czs m h) (m 16) 19)

theorem edge_placed17 : Bound Z η 4552
    ((X 9) * (X 1)) ((X 9) * ((X 16) ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_prot m h).left ((X 9)))

theorem edge_placed18 : Bound Z η 4608
    (((X 16) ^ 19) * (X 9)) ((X 1) * (X 9)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_prot m h).symm.right (m 9))

theorem edge_czr : Bound Z η 18052
    ((X 9) * (X 1)) ((X 1) * (X 9)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed17 m h).trans (edge_czp m h)).trans (edge_placed18 m h))

theorem edge_cz : Bound Z η 54666
    ((X 9) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 9)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (march (edge_czr m h) (m 1) 3)

#print axioms edge_cz

theorem edge_placed21 : Bound Z η 14166
    ((X 16) * (X 1) * (X 1) * (X 1)) (((X 16) ^ 58)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pv m h).symm.left ((X 16)))

theorem edge_placed22 : Bound Z η 14222
    (((X 16) ^ 58)) ((X 1) * (X 1) * (X 1) * (X 16)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pv m h).symm.symm.right (m 16))

theorem edge_cs : Bound Z η 28388
    ((X 16) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 16)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_placed21 m h).trans (edge_placed22 m h))

#print axioms edge_cs

theorem edge_placed24 : Bound Z η 519
    ((X 0) * (X 17)) (((X 0) ^ 4)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pii m h).left ((X 0)))

theorem edge_placed25 : Bound Z η 575
    (((X 0) ^ 4)) ((X 17) * (X 0)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pii m h).symm.right (m 0))

theorem edge_cai : Bound Z η 1094
    ((X 0) * (X 17)) ((X 17) * (X 0)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_placed24 m h).trans (edge_placed25 m h))

theorem edge_placed27 : Bound Z η 397
    ((X 16) * (X 0)) (((X 16) ^ 4)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pa m h).left ((X 16)))

theorem edge_placed28 : Bound Z η 453
    (((X 16) ^ 4)) ((X 0) * (X 16)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pa m h).symm.right (m 16))

theorem edge_csa : Bound Z η 850
    ((X 16) * (X 0)) ((X 0) * (X 16)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_placed27 m h).trans (edge_placed28 m h))

theorem edge_placed33 : Bound Z η 1342
    ((X 0) * (X 17) * (X 16) * (X 17)) ((X 17) * (X 0) * (X 16) * (X 17)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cai m h).right ((m 16).mul (m 17)))

theorem edge_cas1 : Bound Z η 1342
    ((X 0) * (X 17) * (X 16) * (X 17)) ((X 17) * (X 0) * (X 16) * (X 17)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (edge_placed33 m h)

theorem edge_placed35 : Bound Z η 1042
    ((X 17) * (X 0) * (X 16) * (X 17)) ((X 17) * (X 16) * (X 0) * (X 17)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_csa m h).symm.left ((X 17))).right (m 17))

theorem edge_cas2 : Bound Z η 1042
    ((X 17) * (X 0) * (X 16) * (X 17)) ((X 17) * (X 16) * (X 0) * (X 17)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (edge_placed35 m h)

theorem edge_placed37 : Bound Z η 1094
    ((X 17) * (X 16) * (X 0) * (X 17)) ((X 17) * (X 16) * (X 17) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cai m h).left ((X 17) * (X 16)))

theorem edge_cas3 : Bound Z η 1094
    ((X 17) * (X 16) * (X 0) * (X 17)) ((X 17) * (X 16) * (X 17) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (edge_placed37 m h)

theorem edge_placed39 : Bound Z η 548
    ((X 0) * (X 1)) ((X 0) * (X 17) * (X 16) * (X 17)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pr m h).left ((X 0)))

theorem edge_placed40 : Bound Z η 604
    ((X 17) * (X 16) * (X 17) * (X 0)) ((X 1) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pr m h).symm.right (m 0))

theorem edge_car : Bound Z η 4630
    ((X 0) * (X 1)) ((X 1) * (X 0)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed39 m h).trans (((edge_cas1 m h).trans (edge_cas2 m h)).trans (edge_cas3 m h))).trans (edge_placed40 m h))

theorem edge_ca : Bound Z η 14400
    ((X 0) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 0)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (march (edge_car m h) (m 1) 3)

#print axioms edge_ca

end
end MIPStar.Connes.Phase3Gap.Tidal

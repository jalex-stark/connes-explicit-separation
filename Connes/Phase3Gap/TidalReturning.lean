import Connes.Phase3Gap.TidalOrbit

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

theorem edge_pnc : Bound Z η 404
    ((X 10) * (X 4) * (X 10)⁻¹) ((X 3)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c1.right (m 3))

theorem edge_pnc19 : Bound Z η 10222
    ((X 10) * ((X 4) ^ 19) * (X 10)⁻¹) (((X 3) ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatConj (edge_pnc m h) (m 3) 19)

theorem edge_cnc : Bound Z η 66235
    ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) ((X 10) * (X 1) * (X 1) * (X 1) * (X 10)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cn m h).symm.right (m 10).inv)

theorem edge_pcv : Bound Z η 111374
    (((X 4) ^ 19)) ((X 1) * (X 1) * (X 1)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((((edge_pnc19 m h).trans (edge_pbv m h)).trans (edge_cnc m h)).left ((X 10)⁻¹)).right (m 10))

theorem edge_placed83 : Bound Z η 111374
    ((X 4) * (X 1) * (X 1) * (X 1)) (((X 4) ^ 20)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pcv m h).symm.left ((X 4)))

theorem edge_placed84 : Bound Z η 111440
    (((X 4) ^ 20)) ((X 1) * (X 1) * (X 1) * (X 4)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_pcv m h).symm.symm.right (m 4))

theorem edge_cc : Bound Z η 222814
    ((X 4) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 4)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_placed83 m h).trans (edge_placed84 m h))

#print axioms edge_cc

theorem edge_prd : Bound Z η 487
    ((X 1) * (X 4) * (X 1)⁻¹) ((X 5)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c4.right (m 5))

theorem edge_prd19 : Bound Z η 12901
    ((X 1) * ((X 4) ^ 19) * (X 1)⁻¹) (((X 5) ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatConj (edge_prd m h) (m 5) 19)

theorem edge_pcvr : Bound Z η 111544
    ((X 1) * ((X 4) ^ 19) * (X 1)⁻¹) ((X 1) * (X 1) * (X 1)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_pcv m h).left ((X 1))).right (m 1).inv)

theorem edge_pdv : Bound Z η 124445
    (((X 5) ^ 19)) ((X 1) * (X 1) * (X 1)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_prd19 m h).symm.trans (edge_pcvr m h))

theorem edge_crc : Bound Z η 222984
    ((X 1) * (X 4) * (X 1) * (X 1)) (((X 1) ^ 4) * (X 4) * (X 1)⁻¹) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_cc m h).left ((X 1))).right (m 1).inv)

theorem edge_placed91 : Bound Z η 997
    ((X 5) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 4) * (X 1) * (X 1)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_prd m h).symm.right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_placed92 : Bound Z η 487
    (((X 1) ^ 4) * (X 4) * (X 1)⁻¹) ((X 1) * (X 1) * (X 1) * (X 5)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_prd m h).symm.symm.left ((X 1) * (X 1) * (X 1)))

theorem edge_cd : Bound Z η 224468
    ((X 5) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 5)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_placed91 m h).trans (edge_crc m h)).trans (edge_placed92 m h))

#print axioms edge_cd

theorem edge_ptl : Bound Z η 536
    ((X 2)⁻¹ * (X 5) * (X 2)) ((X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c25.right (m 13))

theorem edge_ptl19 : Bound Z η 12730
    ((X 2)⁻¹ * ((X 5) ^ 19) * (X 2)) (((X 13) ^ 19)) := by
  have j : Bound Z η 536 ((X 2)⁻¹ * (X 5) * ((X 2)⁻¹)⁻¹) (X 13) := by
    rw [inv_inv]
    exact edge_ptl m h
  simpa only [inv_inv] using (repeatConj (u := (X 2)⁻¹) j (m 13) 19)

theorem edge_pdvt : Bound Z η 124629
    ((X 2)⁻¹ * ((X 5) ^ 19) * (X 2)) ((X 2)⁻¹ * (X 1) * (X 1) * (X 1) * (X 2)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_pdv m h).left ((X 2)⁻¹)).right (m 2))

theorem edge_ctl : Bound Z η 58984
    ((X 1) * (X 1) * (X 1)) ((X 2)⁻¹ * (X 1) * (X 1) * (X 1) * (X 2)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_ct m h).left ((X 2)⁻¹))

theorem edge_plv : Bound Z η 196343
    (((X 13) ^ 19)) ((X 1) * (X 1) * (X 1)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_ptl19 m h).symm.trans (edge_pdvt m h)).trans (edge_ctl m h).symm)

theorem edge_placed99 : Bound Z η 196343
    ((X 13) * (X 1) * (X 1) * (X 1)) (((X 13) ^ 20)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_plv m h).symm.left ((X 13)))

theorem edge_placed100 : Bound Z η 196477
    (((X 13) ^ 20)) ((X 1) * (X 1) * (X 1) * (X 13)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_plv m h).symm.symm.right (m 13))

theorem edge_cl : Bound Z η 392820
    ((X 13) * (X 1) * (X 1) * (X 1)) ((X 1) * (X 1) * (X 1) * (X 13)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_placed99 m h).trans (edge_placed100 m h))

#print axioms edge_cl

theorem edge_pna : Bound Z η 381
    ((X 10) * (X 0) * (X 10)⁻¹) ((X 13)) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (h.c2.right (m 13))

theorem edge_pan : Bound Z η 22829
    ((X 10) * (X 1) * (X 1) * (X 1) * (X 10)⁻¹) ((X 10) * ((X 0) ^ 19) * (X 10)⁻¹) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_pav m h).symm.left ((X 10))).right (m 10).inv)

theorem edge_pna19 : Bound Z η 9785
    ((X 10) * ((X 0) ^ 19) * (X 10)⁻¹) (((X 13) ^ 19)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (repeatConj (edge_pna m h) (m 13) 19)

theorem edge_pos : Bound Z η 228957
    ((X 10) * (X 1) * (X 1) * (X 1) * (X 10)⁻¹) ((X 1) * (X 1) * (X 1)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_pan m h).trans (edge_pna19 m h)).trans (edge_plv m h))

theorem edge_nleft : Bound Z η 66235
    ((X 10) * (X 1) * (X 1) * (X 1) * (X 10)⁻¹) ((X 1)⁻¹ * (X 1)⁻¹ * (X 1)⁻¹) := by
  simpa only [mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    ((edge_cn m h).right (m 10).inv)

theorem edge_perneg : Bound Z η 295702
    (1) (((X 1) ^ 6)) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (((edge_nleft m h).symm.trans (edge_pos m h)).right (((m 1).mul (m 1)).mul (m 1)))

theorem edge_period : Bound Z η 295702
    (((X 1) ^ 6)) (1) := by
  simpa only [pow_zero, pow_succ, mul_assoc, _root_.mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left] using
    (edge_perneg m h).symm

#print axioms edge_period

end
end MIPStar.Connes.Phase3Gap.Tidal

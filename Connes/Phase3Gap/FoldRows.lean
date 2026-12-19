import Connes.Phase3Gap.FastFold

/-! Strip the final inverse and retain the cost of appending it. -/
namespace MIPStar.Connes.Phase3Gap.FastFold
open ConnesSeven Square Crest Crown
noncomputable section
variable {d k : ℕ} {Z : Rect d k} {η : ℝ} {X : Fin 27 → U d} {Y : Fin 27 → U k}
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

structure Readings (R : ℕ → U d → U d → Prop) (X : Fin 27 → U d) (j0 : U d) : Prop where
  b : R 529 (ad (X 3) (X 0)) (X 4)
  c : R 612 (ad (X 3) (X 4)) (X 5)
  z : R 757 ((X 3)^3) (X 12)
  za : R 602 (ck (X 12) (X 0)) 1
  zr : R 796 (ck (X 12) (X 1)) 1
  d : R 587 (ad (X 1) (X 5)) (X 6)
  e : R 830 (ad (X 1)⁻¹ (X 5)) (X 7)
  u : R 753 (ad (X 1) (X 2)) (X 8)
  v : R 573 (ad (X 1)⁻¹ (X 2)) (X 9)
  i : R 888 ((X 0)^3) (X 19)
  k : R 684 ((X 19) * (X 19)) (X 20)
  a19 : R 826 ((X 20)^3 * (X 0)) 1
  r3 : R 651 ((X 1)^3) 1
  ra : R 962 (ck (X 1) (X 0)) 1
  rb : R 748 (ck (X 1) (X 4)) 1
  cd : R 602 (ck (X 5) (X 6)) 1
  m : R 332 ((X 4) * (X 0)) (X 21)
  n : R 603 ((X 0) * (X 4) * (X 21)⁻¹) (X 13)
  na : R 806 (ck (X 13) (X 0)) 1
  nb : R 592 (ck (X 13) (X 4)) 1
  o : R 460 ((X 8) * (X 2)) (X 22)
  p : R 823 ((X 2) * (X 8) * (X 22)⁻¹) (X 10)
  s : R 677 ((X 9) * (X 8)) (X 23)
  q : R 821 ((X 8) * (X 9) * (X 23)⁻¹) (X 11)
  x : R 565 ((X 10) * (X 11)) (X 24)
  qp : R 938 ((X 11) * (X 10) * (X 24)⁻¹) (X 8)
  tp : R 592 (ck (X 2) (X 10)) 1
  up : R 660 (ck (X 8) (X 10)) 1
  ta : R 768 (ck (X 2) (X 0)) 1
  tb : R 554 (ck (X 2) (X 4)) 1
  tc : R 554 (ck (X 2) (X 5)) 1
  te : R 592 (ck (X 2) (X 7)) 1
  f : R 682 (ad (X 2) (X 6)) (X 17)
  h : R 791 (ad (X 3)⁻¹ (X 13)) (X 14)
  db : R 637 ((X 6) * (X 4)) (X 26)
  j : R 546 ((X 4) * (X 6) * (X 26)⁻¹) (X 15)
  w : R 561 ((X 15) * (X 14)) (X 25)
  move : R 928 ((X 14) * (X 15) * (X 25)⁻¹) (X 17)
  l : R 670 (ad (X 2) (X 12)) (X 16)
  g : R 504 (ad (X 6) (X 16)) (X 18)
  bad : R 660 (ck (X 18) (X 16)) j0

theorem gather (m : ∀ i, Moves Z η (fee i) (X i) (Y i))
    (q : ∀ i, Bound Z η (flag i) (read X (words i)) (target (-1) i)) :
    Readings (Bound Z η) X (-1) := by
  constructor
  · have a := q 0
    rw [word0,sign0] at a
    exact a.strip (m 4)
  · have a := q 1
    rw [word1,sign1] at a
    exact a.strip (m 5)
  · have a := q 2
    rw [word2,sign2] at a
    rw [pow_succ,pow_two]
    exact a.strip (m 12)
  · have a := q 3
    rw [word3,sign3] at a
    rw [formula]
    exact a
  · have a := q 4
    rw [word4,sign4] at a
    rw [formula]
    exact a
  · have a := q 5
    rw [word5,sign5] at a
    exact a.strip (m 6)
  · have a := q 6
    rw [word6,sign6] at a
    rw [ad,inv_inv]
    exact a.strip (m 7)
  · have a := q 7
    rw [word7,sign7] at a
    exact a.strip (m 8)
  · have a := q 8
    rw [word8,sign8] at a
    rw [ad,inv_inv]
    exact a.strip (m 9)
  · have a := q 9
    rw [word9,sign9] at a
    rw [pow_succ,pow_two]
    exact a.strip (m 19)
  · have a := q 10
    rw [word10,sign10] at a
    exact a.strip (m 20)
  · have a := q 11
    rw [word11,sign11] at a
    rw [pow_succ,pow_two]
    exact a
  · have a := q 12
    rw [word12,sign12] at a
    rw [pow_succ,pow_two]
    exact a
  · have a := q 13
    rw [word13,sign13] at a
    rw [formula]
    exact a
  · have a := q 14
    rw [word14,sign14] at a
    rw [formula]
    exact a
  · have a := q 15
    rw [word15,sign15] at a
    rw [formula]
    exact a
  · have a := q 16
    rw [word16,sign16] at a
    exact a.strip (m 21)
  · have a := q 17
    rw [word17,sign17] at a
    exact a.strip (m 13)
  · have a := q 18
    rw [word18,sign18] at a
    rw [formula]
    exact a
  · have a := q 19
    rw [word19,sign19] at a
    rw [formula]
    exact a
  · have a := q 20
    rw [word20,sign20] at a
    exact a.strip (m 22)
  · have a := q 21
    rw [word21,sign21] at a
    exact a.strip (m 10)
  · have a := q 22
    rw [word22,sign22] at a
    exact a.strip (m 23)
  · have a := q 23
    rw [word23,sign23] at a
    exact a.strip (m 11)
  · have a := q 24
    rw [word24,sign24] at a
    exact a.strip (m 24)
  · have a := q 25
    rw [word25,sign25] at a
    exact a.strip (m 8)
  · have a := q 26
    rw [word26,sign26] at a
    rw [formula]
    exact a
  · have a := q 27
    rw [word27,sign27] at a
    rw [formula]
    exact a
  · have a := q 28
    rw [word28,sign28] at a
    rw [formula]
    exact a
  · have a := q 29
    rw [word29,sign29] at a
    rw [formula]
    exact a
  · have a := q 30
    rw [word30,sign30] at a
    rw [formula]
    exact a
  · have a := q 31
    rw [word31,sign31] at a
    rw [formula]
    exact a
  · have a := q 32
    rw [word32,sign32] at a
    exact a.strip (m 17)
  · have a := q 33
    rw [word33,sign33] at a
    rw [ad,inv_inv]
    exact a.strip (m 14)
  · have a := q 34
    rw [word34,sign34] at a
    exact a.strip (m 26)
  · have a := q 35
    rw [word35,sign35] at a
    exact a.strip (m 15)
  · have a := q 36
    rw [word36,sign36] at a
    exact a.strip (m 25)
  · have a := q 37
    rw [word37,sign37] at a
    exact a.strip (m 17)
  · have a := q 38
    rw [word38,sign38] at a
    exact a.strip (m 16)
  · have a := q 39
    rw [word39,sign39] at a
    exact a.strip (m 18)
  · have a := q 40
    rw [word40,sign40] at a
    rw [formula]
    exact a

#print axioms gather
end
end MIPStar.Connes.Phase3Gap.FastFold

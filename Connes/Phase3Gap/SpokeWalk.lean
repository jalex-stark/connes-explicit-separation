import Connes.Phase3Gap.SpokeShear

/-! Every charged test and every mirror on a six-sheet vector is
bounded by a common integer. The long unpriced substitutions are
used only for relations passed through unchanged. -/
namespace MIPStar.Connes.Phase3Gap.Spoke
open Square Crown Crest
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k} {X : Fin 24 → U d} {Y : Fin 24 → U k}
set_option maxHeartbeats 4600000
set_option maxRecDepth 32768

theorem walk (m : ∀ i, Moves Z η (three i) (X i) (Y i))
    (h : Scheme (Bound Z η 22680000) X (-1)) (p : 0 ≤ η)
    (u : Cyclic.TestCore Z (800000*η) X) (c : Full (Bound Z η) X (-1)) (i : Fin 41) :
    Bound Z η 41000000 (read (expand X) (words i)) (target (-1) i) := by
  have pay {a b : U d} {j : ℕ} (t : Bound Z η j a b) (w : j ≤ 41000000) :
      Bound Z η 41000000 a b := t.weaken w p
  have cancel {a b : U d} (f : a = b) : Bound Z η 41000000 a b := by
    rw [f]; exact pay (Bound.same _ _ _) (by decide)
  have core {a b : U d} (t : Bound Z (800000*η) 48 a b) :
      Bound Z η 41000000 a b := AtVec.mono t (by push_cast; linarith only [p])
  fin_cases i
  · change Bound Z η 41000000 (read (expand X) (words 0)) (target (-1) 0)
    rw [word0,sign0]
    exact h.c0.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 1)) (target (-1) 1)
    rw [word1,sign1]
    exact h.c1.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 2)) (target (-1) 2)
    rw [word2,sign2]
    exact h.c2.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 3)) (target (-1) 3)
    rw [word3,sign3]
    exact core u.lamp_a
  · change Bound Z η 41000000 (read (expand X) (words 4)) (target (-1) 4)
    rw [word4,sign4]
    exact core u.lamp_r
  · change Bound Z η 41000000 (read (expand X) (words 5)) (target (-1) 5)
    rw [word5,sign5]
    exact h.c4.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 6)) (target (-1) 6)
    rw [word6,sign6]
    exact cancel (mul_inv_cancel _)
  · change Bound Z η 41000000 (read (expand X) (words 7)) (target (-1) 7)
    rw [word7,sign7]
    exact h.c5.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 8)) (target (-1) 8)
    rw [word8,sign8]
    exact cancel (mul_inv_cancel _)
  · change Bound Z η 41000000 (read (expand X) (words 9)) (target (-1) 9)
    rw [word9,sign9]
    exact h.c7.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 10)) (target (-1) 10)
    rw [word10,sign10]
    exact cancel (mul_inv_cancel _)
  · change Bound Z η 41000000 (read (expand X) (words 11)) (target (-1) 11)
    rw [word11,sign11]
    exact core u.ord
  · change Bound Z η 41000000 (read (expand X) (words 12)) (target (-1) 12)
    rw [word12,sign12]
    exact h.c9.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 13)) (target (-1) 13)
    rw [word13,sign13]
    exact core u.rot
  · change Bound Z η 41000000 (read (expand X) (words 14)) (target (-1) 14)
    rw [word14,sign14]
    exact h.c10.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 15)) (target (-1) 15)
    rw [word15,sign15]
    exact h.c11.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 16)) (target (-1) 16)
    rw [word16,sign16]
    exact cancel (mul_inv_cancel _)
  · change Bound Z η 41000000 (read (expand X) (words 17)) (target (-1) 17)
    rw [word17,sign17]
    have t := Spoke.triangle c.c33 c.c12 (m 11)
    exact pay t (by decide)
  · change Bound Z η 41000000 (read (expand X) (words 18)) (target (-1) 18)
    rw [word18,sign18]
    exact pay (na m c) (by decide)
  · change Bound Z η 41000000 (read (expand X) (words 19)) (target (-1) 19)
    rw [word19,sign19]
    exact h.c14.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 20)) (target (-1) 20)
    rw [word20,sign20]
    exact cancel (mul_inv_cancel _)
  · change Bound Z η 41000000 (read (expand X) (words 21)) (target (-1) 21)
    rw [word21,sign21]
    have t := Spoke.shear m c
    exact pay t (by decide)
  · change Bound Z η 41000000 (read (expand X) (words 22)) (target (-1) 22)
    rw [word22,sign22]
    exact cancel (mul_inv_cancel _)
  · change Bound Z η 41000000 (read (expand X) (words 23)) (target (-1) 23)
    rw [word23,sign23]
    have t := Spoke.second m c
    exact pay t (by decide)
  · change Bound Z η 41000000 (read (expand X) (words 24)) (target (-1) 24)
    rw [word24,sign24]
    exact cancel (mul_inv_cancel _)
  · change Bound Z η 41000000 (read (expand X) (words 25)) (target (-1) 25)
    rw [word25,sign25]
    have t := Spoke.qp c
    exact pay t (by decide)
  · change Bound Z η 41000000 (read (expand X) (words 26)) (target (-1) 26)
    rw [word26,sign26]
    have t := Spoke.switch c.c16 (m 8)
    exact pay t (by decide)
  · change Bound Z η 41000000 (read (expand X) (words 27)) (target (-1) 27)
    rw [word27,sign27]
    exact h.c19.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 28)) (target (-1) 28)
    rw [word28,sign28]
    exact h.c20.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 29)) (target (-1) 29)
    rw [word29,sign29]
    exact h.c21.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 30)) (target (-1) 30)
    rw [word30,sign30]
    exact h.c22.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 31)) (target (-1) 31)
    rw [word31,sign31]
    have t := Spoke.central_e m c
    exact pay t (by decide)
  · change Bound Z η 41000000 (read (expand X) (words 32)) (target (-1) 32)
    rw [word32,sign32]
    exact h.c24.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 33)) (target (-1) 33)
    rw [word33,sign33]
    exact h.c25.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 34)) (target (-1) 34)
    rw [word34,sign34]
    exact h.c26.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 35)) (target (-1) 35)
    rw [word35,sign35]
    exact h.c27.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 36)) (target (-1) 36)
    rw [word36,sign36]
    exact h.c28.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 37)) (target (-1) 37)
    rw [word37,sign37]
    exact h.c29.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 38)) (target (-1) 38)
    rw [word38,sign38]
    exact h.c30.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 39)) (target (-1) 39)
    rw [word39,sign39]
    exact h.c31.weaken (by decide) p
  · change Bound Z η 41000000 (read (expand X) (words 40)) (target (-1) 40)
    rw [word40,sign40]
    exact h.c32.weaken (by decide) p

#print axioms walk
end
end MIPStar.Connes.Phase3Gap.Spoke

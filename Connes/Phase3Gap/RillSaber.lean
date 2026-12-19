import Connes.Phase3Gap.Rill
import Connes.Phase3Gap.LaneSaber

/-! Charge the two directions of a cycle separately when this
shortens the proof. The input table and letters are unchanged. -/
namespace MIPStar.Connes.Phase3Gap.RillSaber
open Square Win Saber LaneSaber
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
variable {G : Type} [Group G]
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

structure Inputs (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop where
  c0 : R 305 ((X 10) * (X 3) * (X 10)⁻¹ * (X 0)⁻¹) 1
  c1 : R 270 ((X 10) * (X 4) * (X 10)⁻¹ * (X 3)⁻¹) 1
  c2 : R 247 ((X 10) * (X 0) * (X 10)⁻¹ * (X 13)⁻¹) 1
  c3 : R 300 ((X 9) * (X 16) * (X 9)⁻¹ * (X 16)⁻¹) 1
  c4 : R 295 ((X 1) * (X 4) * (X 1)⁻¹ * (X 5)⁻¹) 1
  c5 : R 222 ((X 8) * (X 3) * (X 8)⁻¹ * (X 0)) 1
  c6 : R 304 ((X 4) * (X 13) * (X 4)⁻¹ * (X 13)⁻¹) 1
  c7 : R 341 ((X 16) * (X 16) * (X 16) * (X 0)⁻¹) 1
  c8 : R 327 ((X 0) * (X 0) * (X 0) * (X 17)⁻¹) 1
  c9 : R 378 ((X 17) * (X 16) * (X 17) * (X 1)⁻¹) 1
  c10 : R 184 ((X 0) * (X 4) * (X 0)⁻¹ * (X 18)⁻¹) 1
  c11 : R 210 ((X 11)⁻¹ * (X 4) * (X 11) * (X 4)⁻¹) 1
  c12 : R 276 ((X 9) * (X 3) * (X 9)⁻¹ * (X 3)⁻¹) 1
  c13 : R 335 ((X 9) * (X 4) * (X 9)⁻¹ * (X 4)⁻¹) 1
  c14 : R 212 ((X 10) * (X 11) * (X 10)⁻¹ * (X 12)⁻¹) 1
  c15 : R 208 ((X 8) * (X 7) * (X 8)⁻¹ * (X 6)) 1
  c16 : R 224 ((X 6) * (X 0) * (X 6)⁻¹ * (X 0)⁻¹) 1
  c17 : R 379 ((X 8) * (X 8) * (X 1)⁻¹) 1
  c18 : R 413 ((X 2) * (X 6) * (X 2)⁻¹ * (X 19)⁻¹) 1
  c19 : R 427 ((X 8) * (X 2) * (X 8)⁻¹ * (X 7)) 1
  c20 : R 239 ((X 6) * (X 7) * (X 6)⁻¹ * (X 7)⁻¹) 1
  c21 : R 433 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c22 : R 178 ((X 6) * (X 4) * (X 6)⁻¹ * (X 4)⁻¹) 1
  c23 : R 261 ((X 11)⁻¹ * (X 12)⁻¹ * (X 5)⁻¹ * (X 14)⁻¹) 1
  c24 : R 174 ((X 14) * (X 11) * (X 12)) 1
  c25 : R 402 ((X 2)⁻¹ * (X 5) * (X 2) * (X 13)⁻¹) 1
  c26 : R 415 ((X 13)⁻¹ * (X 9) * (X 13) * (X 15)⁻¹) 1
  c27 : R 632 ((X 15) * (X 9)⁻¹ * (X 15) * (X 9)⁻¹) j
  c28 : R 195 ((X 11)⁻¹ * (X 4) * (X 18)⁻¹) 1
  c29 : R 150 ((X 6) * (X 7) * (X 19)⁻¹) 1

theorem seed0 : Crest.Bound s.Z ε 0 (letters s 0)⁻¹ (s.ray 3 0 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 3 3 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed1 : Crest.Bound s.Z ε 0 (letters s 1)⁻¹ (s.ray 5 0 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 5 1 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed2 : Crest.Bound s.Z ε 0 (letters s 2)⁻¹ (s.ray 6 2 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 6 1 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed3 : Crest.Bound s.Z ε 0 (letters s 3)⁻¹ (s.ray 7 0 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 7 2 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed4 : Crest.Bound s.Z ε 0 (letters s 4)⁻¹ (s.ray 8 1 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 8 2 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed5 : Crest.Bound s.Z ε 0 (letters s 5)⁻¹ (s.ray 26 1 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 26 3 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed6 : Crest.Bound s.Z ε 0 (letters s 6)⁻¹ (s.ray 9 3 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 9 1 3 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed7 : Crest.Bound s.Z ε 0 (letters s 7)⁻¹ (s.ray 10 2 0 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 10 0 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed8 : Crest.Bound s.Z ε 0 (letters s 8)⁻¹ (s.ray 11 0 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 11 3 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed9 : Crest.Bound s.Z ε 0 (letters s 9)⁻¹ (s.ray 12 3 0 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 12 0 3 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed10 : Crest.Bound s.Z ε 0 (letters s 10)⁻¹ (s.ray 13 3 0 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 13 0 3 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed11 : Crest.Bound s.Z ε 0 (letters s 11)⁻¹ (s.ray 14 1 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 14 3 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed12 : Crest.Bound s.Z ε 0 (letters s 12)⁻¹ (s.ray 21 0 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 21 2 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed13 : Crest.Bound s.Z ε 0 (letters s 13)⁻¹ (s.ray 15 2 0 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 15 0 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed14 : Crest.Bound s.Z ε 0 (letters s 14)⁻¹ (s.ray 45 3 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 45 2 3 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed15 : Crest.Bound s.Z ε 0 (letters s 15)⁻¹ (s.ray 16 1 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 16 2 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed16 : Crest.Bound s.Z ε 0 (letters s 16)⁻¹ (s.ray 17 0 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 17 2 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed17 : Crest.Bound s.Z ε 0 (letters s 17)⁻¹ (s.ray 19 0 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 19 3 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed18 : Crest.Bound s.Z ε 0 (letters s 18)⁻¹ (s.ray 32 3 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 32 2 3 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed19 : Crest.Bound s.Z ε 0 (letters s 19)⁻¹ (s.ray 40 3 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 40 1 3 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem arc0 : Crest.Bound s.Z ε 305
    ((letters s 10) * (letters s 3) * (letters s 10)⁻¹ * (letters s 0)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 261 (((letters s 10) * (letters s 3) * (letters s 10)⁻¹)⁻¹) (((s.ray 22 2 3 false) * (s.ray 22 3 1 false) * (s.ray 22 1 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 10)) (Lane.forward s (z:=2) e13_13.flip)) (Rill.directly s e13_01 e22_01)) (Attempt.Match.mul ((h22_13 s).ticket (r23_13 s).reverse) ((h22_23 s).flip.ticket (r9_23 s).reverse)))
  have q : Crest.Bound s.Z ε 44 ((letters s 0)⁻¹) ((s.ray 22 0 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (seed0 s) (Rill.directly s e3_03 e4_03)) (Lane.forward s (z:=0) e4_23.flip)) (Rill.directly s e4_02 e22_02))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc1 : Crest.Bound s.Z ε 270
    ((letters s 10) * (letters s 4) * (letters s 10)⁻¹ * (letters s 3)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 255 (((letters s 10) * (letters s 4) * (letters s 10)⁻¹)⁻¹) (((s.ray 23 2 1 false) * (s.ray 23 1 3 false) * (s.ray 23 3 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 10)) (Rill.directly s e13_03 e23_03)) (Attempt.Match.mul ((h23_13 s).flip.ticket (r22_13 s).reverse) ((h23_12 s).ticket (r11_12 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 3)⁻¹) ((s.ray 23 0 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed3 s) (Rill.directly s e7_02 e23_02))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc2 : Crest.Bound s.Z ε 247
    ((letters s 10) * (letters s 0) * (letters s 10)⁻¹ * (letters s 13)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 5 (((letters s 10))⁻¹) (((s.ray 24 0 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (seed10 s) (Rill.directly s e13_03.flip e24_03.flip))
  have q : Crest.Bound s.Z ε 242 ((letters s 0) * (letters s 10)⁻¹ * (letters s 13)⁻¹) ((s.ray 24 3 1 false) * (s.ray 24 1 2 false) * (s.ray 24 2 0 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 0)) (Rill.directly s e3_03.flip e4_03.flip)) (Lane.back s (z:=0) e4_01)) (Rill.directly s e4_13.flip e24_13.flip)) (Attempt.Match.mul ((h24_12 s).ticket (r11_12 s).reverse) ((h24_02 s).flip.ticket (r28_02 s).reverse)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc3 : Crest.Bound s.Z ε 300
    ((letters s 9) * (letters s 16) * (letters s 9)⁻¹ * (letters s 16)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 285 (((letters s 9) * (letters s 16) * (letters s 9)⁻¹)⁻¹) (((s.ray 25 2 3 false) * (s.ray 25 3 1 false) * (s.ray 25 1 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 9)) (Lane.forward s (z:=2) e12_13.flip)) (Rill.directly s e12_01 e25_01)) (Attempt.Match.mul ((h25_13 s).ticket (r19_13 s).reverse) ((h25_23 s).flip.ticket (r8_23 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 16)⁻¹) ((s.ray 25 0 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed16 s) (Rill.directly s e17_02 e25_02))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc4 : Crest.Bound s.Z ε 295
    ((letters s 1) * (letters s 4) * (letters s 1)⁻¹ * (letters s 5)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 295 (((letters s 1) * (letters s 4) * (letters s 1)⁻¹)⁻¹) (((s.ray 26 3 2 false) * (s.ray 26 2 0 false) * (s.ray 26 0 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 1)) (Rill.directly s e5_01.flip e26_01.flip)) (Attempt.Match.mul ((h26_02 s).ticket (r22_02 s).reverse) ((h26_23 s).ticket (r6_23 s).reverse)))
  have q : Crest.Bound s.Z ε 0 ((letters s 5)⁻¹) ((s.ray 26 1 3 false)) := by
    simpa only [mul_assoc] using (seed5 s)
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc5 : Crest.Bound s.Z ε 222
    ((letters s 8) * (letters s 3) * (letters s 8)⁻¹ * (letters s 0)) 1 := by
  have p : Crest.Bound s.Z ε 127 (((letters s 8) * (letters s 3))⁻¹) (((s.ray 27 1 2 false) * (s.ray 27 2 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed3 s) (Rill.directly s e7_02 e27_02)) ((h27_12 s).flip.ticket (r17_12 s).reverse))
  have q : Crest.Bound s.Z ε 95 ((letters s 8)⁻¹ * (letters s 0)) ((s.ray 27 0 3 false) * (s.ray 27 3 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (seed8 s) (Rill.directly s e11_03 e27_03)) (Rill.common (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 0)) (Rill.directly s e3_03.flip e4_03.flip)) (Lane.back s (z:=0) e4_01)) (Rill.directly s e4_13.flip e27_13.flip)) (mirror_all s 0)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc6 : Crest.Bound s.Z ε 304
    ((letters s 4) * (letters s 13) * (letters s 4)⁻¹ * (letters s 13)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 299 (((letters s 4) * (letters s 13) * (letters s 4)⁻¹)⁻¹) (((s.ray 28 0 3 false) * (s.ray 28 3 1 false) * (s.ray 28 1 2 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 4)) (Rill.directly s e8_12.flip e28_12.flip)) (Attempt.Match.mul ((h28_13 s).ticket (r28_13 s).reverse) ((h28_03 s).flip.ticket (r13_03 s).reverse)))
  have q : Crest.Bound s.Z ε 5 ((letters s 13)⁻¹) ((s.ray 28 2 0 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed13 s) (Rill.directly s e15_02.flip e28_02.flip))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc7 : Crest.Bound s.Z ε 341
    ((letters s 16) * (letters s 16) * (letters s 16) * (letters s 0)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 297 (((letters s 16) * (letters s 16) * (letters s 16))⁻¹) (((s.ray 29 2 3 false) * (s.ray 29 3 1 false) * (s.ray 29 1 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed16 s) (Lane.forward s (z:=1) e17_12.flip)) (Rill.directly s e17_01 e29_01)) (Attempt.Match.mul ((h29_13 s).ticket (r19_13 s).reverse) ((h29_23 s).flip.ticket (r3_23 s).reverse)))
  have q : Crest.Bound s.Z ε 44 ((letters s 0)⁻¹) ((s.ray 29 0 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (seed0 s) (Rill.directly s e3_03 e4_03)) (Lane.forward s (z:=0) e4_23.flip)) (Rill.directly s e4_02 e29_02))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc8 : Crest.Bound s.Z ε 327
    ((letters s 0) * (letters s 0) * (letters s 0) * (letters s 17)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 312 (((letters s 0) * (letters s 0) * (letters s 0))⁻¹) (((s.ray 30 3 1 false) * (s.ray 30 1 2 false) * (s.ray 30 2 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (seed0 s) (Rill.directly s e3_03 e4_03)) (Lane.forward s (z:=0) e4_23.flip)) (Rill.directly s e4_02 e30_02)) (Attempt.Match.mul ((h30_12 s).flip.ticket (r14_12 s).reverse) ((h30_13 s).ticket (r24_13 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 17)⁻¹) ((s.ray 30 0 3 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed17 s) (Rill.directly s e19_03 e30_03))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc9 : Crest.Bound s.Z ε 378
    ((letters s 17) * (letters s 16) * (letters s 17) * (letters s 1)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 363 (((letters s 17) * (letters s 16) * (letters s 17))⁻¹) (((s.ray 31 1 2 false) * (s.ray 31 2 3 false) * (s.ray 31 3 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed17 s) (Rill.directly s e19_03 e31_03)) (Attempt.Match.mul ((h31_23 s).flip.ticket (r3_23 s).reverse) ((h31_12 s).flip.ticket (r18_12 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 1)⁻¹) ((s.ray 31 0 1 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed1 s) (Rill.directly s e5_01 e31_01))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc10 : Crest.Bound s.Z ε 184
    ((letters s 0) * (letters s 4) * (letters s 0)⁻¹ * (letters s 18)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 184 (((letters s 0) * (letters s 4) * (letters s 0)⁻¹)⁻¹) (((s.ray 32 2 0 false) * (s.ray 32 0 1 false) * (s.ray 32 1 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 0)) (Rill.directly s e3_03.flip e4_03.flip)) (Lane.back s (z:=0) e4_01)) (Rill.directly s e4_13.flip e32_13.flip)) (Attempt.Match.mul ((h32_01 s).flip.ticket (r7_01 s).reverse) (Rill.common (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (seed0 s) (Rill.directly s e3_03 e4_03)) (Lane.forward s (z:=0) e4_23.flip)) (Rill.directly s e4_02 e32_02)) (mirror_all s 0).inv)))
  have q : Crest.Bound s.Z ε 0 ((letters s 18)⁻¹) ((s.ray 32 3 2 false)) := by
    simpa only [mul_assoc] using (seed18 s)
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc11 : Crest.Bound s.Z ε 210
    ((letters s 11)⁻¹ * (letters s 4) * (letters s 11) * (letters s 4)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 195 (((letters s 11)⁻¹ * (letters s 4) * (letters s 11))⁻¹) (((s.ray 33 2 0 false) * (s.ray 33 0 3 false) * (s.ray 33 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed11 s) (Rill.directly s e14_13 e33_13)) (Attempt.Match.mul ((h33_03 s).flip.ticket (r13_03 s).reverse) ((h33_02 s).ticket (r27_02 s))))
  have q : Crest.Bound s.Z ε 15 ((letters s 4)⁻¹) ((s.ray 33 1 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed4 s) (Rill.directly s e8_12 e33_12))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc12 : Crest.Bound s.Z ε 276
    ((letters s 9) * (letters s 3) * (letters s 9)⁻¹ * (letters s 3)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 261 (((letters s 9) * (letters s 3) * (letters s 9)⁻¹)⁻¹) (((s.ray 34 2 3 false) * (s.ray 34 3 1 false) * (s.ray 34 1 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 9)) (Lane.forward s (z:=2) e12_13.flip)) (Rill.directly s e12_01 e34_01)) (Attempt.Match.mul ((h34_13 s).ticket (r23_13 s).reverse) ((h34_23 s).flip.ticket (r8_23 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 3)⁻¹) ((s.ray 34 0 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed3 s) (Rill.directly s e7_02 e34_02))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc13 : Crest.Bound s.Z ε 335
    ((letters s 9) * (letters s 4) * (letters s 9)⁻¹ * (letters s 4)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 192 (((letters s 9) * (letters s 4))⁻¹) (((s.ray 35 2 1 false) * (s.ray 35 1 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (Rill.passStart (Rill.passEnd (seed4 s) (Lane.forward s (z:=2) e8_02.flip)) (Lane.forward s (z:=2) e8_13.flip) (mirror_all s 4).inv) (Rill.directly s e8_03.flip e20_03.flip)) (Lane.back s (z:=0) e20_01)) (Rill.directly s e20_13.flip e35_13.flip)) ((h35_12 s).ticket (r12_12 s).reverse))
  have q : Crest.Bound s.Z ε 143 ((letters s 9)⁻¹ * (letters s 4)⁻¹) ((s.ray 35 3 0 false) * (s.ray 35 0 2 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (seed9 s) (Rill.directly s e12_03.flip e35_03.flip)) ((h35_02 s).ticket (r22_02 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc14 : Crest.Bound s.Z ε 212
    ((letters s 10) * (letters s 11) * (letters s 10)⁻¹ * (letters s 12)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 197 (((letters s 10) * (letters s 11) * (letters s 10)⁻¹)⁻¹) (((s.ray 36 2 3 false) * (s.ray 36 3 1 false) * (s.ray 36 1 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 10)) (Lane.forward s (z:=2) e13_13.flip)) (Rill.directly s e13_01 e36_01)) (Attempt.Match.mul ((h36_13 s).ticket (r20_13 s).reverse) ((h36_23 s).flip.ticket (r9_23 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 12)⁻¹) ((s.ray 36 0 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed12 s) (Rill.directly s e21_02 e36_02))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc15 : Crest.Bound s.Z ε 208
    ((letters s 8) * (letters s 7) * (letters s 8)⁻¹ * (letters s 6)) 1 := by
  have p : Crest.Bound s.Z ε 15 (((letters s 8))⁻¹) (((s.ray 37 3 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (seed8 s) (Rill.directly s e11_03 e37_03))
  have q : Crest.Bound s.Z ε 193 ((letters s 7) * (letters s 8)⁻¹ * (letters s 6)) ((s.ray 37 0 2 false) * (s.ray 37 2 1 false) * (s.ray 37 1 3 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 7)) (Rill.directly s e10_02 e37_02)) (Attempt.Match.mul ((h37_12 s).flip.ticket (r17_12 s).reverse) ((h37_13 s).ticket (r21_13 s))))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc16 : Crest.Bound s.Z ε 224
    ((letters s 6) * (letters s 0) * (letters s 6)⁻¹ * (letters s 0)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 15 (((letters s 6))⁻¹) (((s.ray 38 1 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (seed6 s) (Rill.directly s e9_13.flip e38_13.flip))
  have q : Crest.Bound s.Z ε 209 ((letters s 0) * (letters s 6)⁻¹ * (letters s 0)⁻¹) ((s.ray 38 3 0 false) * (s.ray 38 0 2 false) * (s.ray 38 2 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 0)) (Rill.directly s e3_03.flip e38_03.flip)) (Attempt.Match.mul ((h38_02 s).ticket (r21_02 s).reverse) ((h38_12 s).flip.ticket (r14_12 s).reverse)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc17 : Crest.Bound s.Z ε 379
    ((letters s 8) * (letters s 8) * (letters s 1)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 15 (((letters s 8))⁻¹) (((s.ray 39 3 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (seed8 s) (Rill.directly s e11_03 e39_03))
  have q : Crest.Bound s.Z ε 364 ((letters s 8) * (letters s 1)⁻¹) ((s.ray 39 0 2 false) * (s.ray 39 2 3 false)) := by
    simpa only [mul_assoc] using (Rill.join (Rill.matchBound ((h39_02 s).ticket (r26_02 s))) ((h39_23 s).ticket (r6_23 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc18 : Crest.Bound s.Z ε 413
    ((letters s 2) * (letters s 6) * (letters s 2)⁻¹ * (letters s 19)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 15 (((letters s 2))⁻¹) (((s.ray 40 1 2 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (seed2 s) (Rill.directly s e6_12.flip e40_12.flip))
  have q : Crest.Bound s.Z ε 398 ((letters s 6) * (letters s 2)⁻¹ * (letters s 19)⁻¹) ((s.ray 40 2 0 false) * (s.ray 40 0 3 false) * (s.ray 40 3 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Rill.matchBound ((h40_02 s).flip.ticket (r21_02 s))) (Attempt.Match.mul ((h40_03 s).ticket (r15_03 s).reverse) ((h40_13 s).flip.ticket (r25_13 s).reverse)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc19 : Crest.Bound s.Z ε 427
    ((letters s 8) * (letters s 2) * (letters s 8)⁻¹ * (letters s 7)) 1 := by
  have p : Crest.Bound s.Z ε 118 (((letters s 8))⁻¹) (((s.ray 41 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (Rill.passStart (Crest.Bound.trans (seed8 s) (Rill.directly s e11_03 e39_03)) (Lane.forward s (z:=0) e39_01.flip) (mirror_all s 8).inv) (Rill.directly s e39_13 e41_13))
  have q : Crest.Bound s.Z ε 309 ((letters s 2) * (letters s 8)⁻¹ * (letters s 7)) ((s.ray 41 1 2 false) * (s.ray 41 2 0 false) * (s.ray 41 0 3 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 2)) (Rill.directly s e6_12 e41_12)) (Attempt.Match.mul ((h41_02 s).flip.ticket (r26_02 s).reverse) ((h41_03 s).ticket (r16_03 s))))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc20 : Crest.Bound s.Z ε 239
    ((letters s 6) * (letters s 7) * (letters s 6)⁻¹ * (letters s 7)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 135 (((letters s 6) * (letters s 7))⁻¹) (((s.ray 42 1 0 false) * (s.ray 42 0 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passStart (seed7 s) (Lane.forward s (z:=0) e10_23.flip) (mirror_all s 7).inv) (Rill.directly s e10_03.flip e42_03.flip)) ((h42_01 s).ticket (r5_01 s).reverse))
  have q : Crest.Bound s.Z ε 104 ((letters s 6)⁻¹ * (letters s 7)⁻¹) ((s.ray 42 3 2 false) * (s.ray 42 2 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed6 s) (Lane.forward s (z:=1) e9_12)) (Rill.directly s e9_23.flip e42_23.flip)) (Rill.common (Crest.Bound.trans (Rill.passEnd (seed7 s) (Lane.back s (z:=0) e10_01)) (Rill.directly s e10_12.flip e42_12.flip)) (mirror_all s 7).inv))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc21 : Crest.Bound s.Z ε 433
    ((letters s 2) * (letters s 4) * (letters s 2)⁻¹ * (letters s 4)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 15 (((letters s 2))⁻¹) (((s.ray 43 1 2 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (seed2 s) (Rill.directly s e6_12.flip e43_12.flip))
  have q : Crest.Bound s.Z ε 418 ((letters s 4) * (letters s 2)⁻¹ * (letters s 4)⁻¹) ((s.ray 43 2 0 false) * (s.ray 43 0 3 false) * (s.ray 43 3 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 4)) (Rill.directly s e8_12.flip e20_12.flip)) (Lane.forward s (z:=0) e20_01.flip)) (Rill.directly s e20_02.flip e43_02.flip)) (Attempt.Match.mul ((h43_03 s).ticket (r15_03 s).reverse) ((h43_13 s).flip.ticket (r22_13 s).reverse)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc22 : Crest.Bound s.Z ε 178
    ((letters s 6) * (letters s 4) * (letters s 6)⁻¹ * (letters s 4)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 163 (((letters s 6) * (letters s 4) * (letters s 6)⁻¹)⁻¹) (((s.ray 44 2 0 false) * (s.ray 44 0 3 false) * (s.ray 44 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 6)) (Rill.directly s e9_13 e44_13)) (Attempt.Match.mul ((h44_03 s).flip.ticket (r13_03 s).reverse) ((h44_02 s).ticket (r21_02 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 4)⁻¹) ((s.ray 44 1 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed4 s) (Rill.directly s e8_12 e44_12))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc23 : Crest.Bound s.Z ε 261
    ((letters s 11)⁻¹ * (letters s 12)⁻¹ * (letters s 5)⁻¹ * (letters s 14)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 261 (((letters s 11)⁻¹ * (letters s 12)⁻¹ * (letters s 5)⁻¹)⁻¹) (((s.ray 45 2 0 false) * (s.ray 45 0 1 false) * (s.ray 45 1 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 5)) (Rill.directly s e26_13.flip e45_13.flip)) (Attempt.Match.mul ((h45_01 s).flip.ticket (r4_01 s)) ((h45_02 s).ticket (r27_02 s))))
  have q : Crest.Bound s.Z ε 0 ((letters s 14)⁻¹) ((s.ray 45 3 2 false)) := by
    simpa only [mul_assoc] using (seed14 s)
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc24 : Crest.Bound s.Z ε 174
    ((letters s 14) * (letters s 11) * (letters s 12)) 1 := by
  have p : Crest.Bound s.Z ε 19 ((1 * (letters s 14))⁻¹) (((s.ray 46 0 2 false) * (s.ray 46 2 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed14 s) (Rill.directly s e45_23.flip e46_23.flip)) (blank s (Lane.forward s (z:=2) e46_02.flip)))
  have q : Crest.Bound s.Z ε 155 ((letters s 11) * (letters s 12)) ((s.ray 46 3 1 false) * (s.ray 46 1 0 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 11)) (Rill.directly s e14_13.flip e46_13.flip)) ((h46_01 s).flip.ticket (r4_01 s)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc, one_mul, mul_one] using eq

theorem arc25 : Crest.Bound s.Z ε 402
    ((letters s 2)⁻¹ * (letters s 5) * (letters s 2) * (letters s 13)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 253 (((letters s 2)⁻¹ * (letters s 5))⁻¹) (((s.ray 47 0 3 false) * (s.ray 47 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed5 s) (Rill.directly s e26_13 e47_13)) ((h47_03 s).flip.ticket (r15_03 s)))
  have q : Crest.Bound s.Z ε 149 ((letters s 2) * (letters s 13)⁻¹) ((s.ray 47 1 2 false) * (s.ray 47 2 0 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 2)) (Rill.directly s e6_12 e47_12)) ((h47_02 s).flip.ticket (r28_02 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc26 : Crest.Bound s.Z ε 415
    ((letters s 13)⁻¹ * (letters s 9) * (letters s 13) * (letters s 15)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 400 (((letters s 13)⁻¹ * (letters s 9) * (letters s 13))⁻¹) (((s.ray 48 2 0 false) * (s.ray 48 0 3 false) * (s.ray 48 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Rill.matchBound ((h48_13 s).ticket (r28_13 s).reverse)) (Attempt.Match.mul ((h48_03 s).flip.ticket (r12_03 s).reverse) ((h48_02 s).ticket (r28_02 s))))
  have q : Crest.Bound s.Z ε 15 ((letters s 15)⁻¹) ((s.ray 48 1 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed15 s) (Rill.directly s e16_12 e48_12))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc28 : Crest.Bound s.Z ε 195
    ((letters s 11)⁻¹ * (letters s 4) * (letters s 18)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 180 (((letters s 11)⁻¹ * (letters s 4))⁻¹) (((s.ray 33 2 0 false) * (s.ray 33 0 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Rill.matchBound ((h33_03 s).flip.ticket (r13_03 s).reverse)) ((h33_02 s).ticket (r27_02 s)))
  have q : Crest.Bound s.Z ε 15 ((letters s 18)⁻¹) ((s.ray 33 3 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed18 s) (Rill.directly s e32_23.flip e33_23.flip))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc29 : Crest.Bound s.Z ε 150
    ((letters s 6) * (letters s 7) * (letters s 19)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 135 (((letters s 6) * (letters s 7))⁻¹) (((s.ray 42 1 0 false) * (s.ray 42 0 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passStart (seed7 s) (Lane.forward s (z:=0) e10_23.flip) (mirror_all s 7).inv) (Rill.directly s e10_03.flip e42_03.flip)) ((h42_01 s).ticket (r5_01 s).reverse))
  have q : Crest.Bound s.Z ε 15 ((letters s 19)⁻¹) ((s.ray 42 3 1 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed19 s) (Rill.directly s e40_13.flip e42_13.flip))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem small : Inputs (Crest.Bound s.Z ε) (letters s) (-1) := by
  constructor
  · exact arc0 s
  · exact arc1 s
  · exact arc2 s
  · exact arc3 s
  · exact arc4 s
  · exact arc5 s
  · exact arc6 s
  · exact arc7 s
  · exact arc8 s
  · exact arc9 s
  · exact arc10 s
  · exact arc11 s
  · exact arc12 s
  · exact arc13 s
  · exact arc14 s
  · exact arc15 s
  · exact arc16 s
  · exact arc17 s
  · exact arc18 s
  · exact arc19 s
  · exact arc20 s
  · exact arc21 s
  · exact arc22 s
  · exact arc23 s
  · exact arc24 s
  · exact arc25 s
  · exact arc26 s
  · exact LaneSaber.walk27 s
  · exact arc28 s
  · exact arc29 s

#print axioms small

end
end MIPStar.Connes.Phase3Gap.RillSaber

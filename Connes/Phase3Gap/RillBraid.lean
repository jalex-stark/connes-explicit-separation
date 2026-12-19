import Connes.Phase3Gap.Rill
import Connes.Phase3Gap.LaneBraid

/-! Charge the two directions of a cycle separately when this
shortens the proof. The input table and letters are unchanged. -/
namespace MIPStar.Connes.Phase3Gap.RillBraid
open Square Win Braid.Frame LaneBraid
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
variable {G : Type} [Group G]
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

structure Inputs (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop where
  c0 : R 333 ((X 10) * (X 3) * (X 10)⁻¹ * (X 0)⁻¹) 1
  c1 : R 160 ((X 10) * (X 4) * (X 10)⁻¹ * (X 3)⁻¹) 1
  c2 : R 186 ((X 10) * (X 0) * (X 10)⁻¹ * (X 13)⁻¹) 1
  c3 : R 453 ((X 9) * (X 16) * (X 9)⁻¹ * (X 16)⁻¹) 1
  c4 : R 241 ((X 1) * (X 4) * (X 1)⁻¹ * (X 5)⁻¹) 1
  c5 : R 340 ((X 8) * (X 0) * (X 8)⁻¹ * (X 3)⁻¹) 1
  c6 : R 210 ((X 4) * (X 5) * (X 4)⁻¹ * (X 5)⁻¹) 1
  c7 : R 329 ((X 16) * (X 16) * (X 16) * (X 0)⁻¹) 1
  c8 : R 312 ((X 0) * (X 0) * (X 0) * (X 17)⁻¹) 1
  c9 : R 547 ((X 17) * (X 16) * (X 17) * (X 1)⁻¹) 1
  c10 : R 301 ((X 1) * (X 1) * (X 1)) 1
  c11 : R 298 ((X 0) * (X 4)⁻¹ * (X 0)⁻¹ * (X 18)⁻¹) 1
  c12 : R 190 ((X 11) * (X 4)⁻¹ * (X 11)⁻¹ * (X 4)) 1
  c13 : R 460 ((X 9) * (X 3) * (X 9)⁻¹ * (X 3)⁻¹) 1
  c14 : R 402 ((X 9) * (X 4) * (X 9)⁻¹ * (X 4)⁻¹) 1
  c15 : R 145 ((X 10) * (X 11) * (X 10)⁻¹ * (X 12)⁻¹) 1
  c16 : R 298 ((X 1) * (X 2) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c17 : R 190 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c18 : R 289 ((X 8) * (X 8) * (X 1)⁻¹) 1
  c19 : R 180 ((X 2) * (X 6) * (X 2)⁻¹ * (X 19)⁻¹) 1
  c20 : R 379 ((X 8) * (X 2) * (X 8)⁻¹ * (X 7)) 1
  c21 : R 232 ((X 7) * (X 6) * (X 7)⁻¹ * (X 6)⁻¹) 1
  c22 : R 198 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c23 : R 241 ((X 6) * (X 4) * (X 6)⁻¹ * (X 4)⁻¹) 1
  c24 : R 235 ((X 11)⁻¹ * (X 12)⁻¹ * (X 5)⁻¹ * (X 14)⁻¹) 1
  c25 : R 162 ((X 14) * (X 11) * (X 12)) 1
  c26 : R 160 ((X 2)⁻¹ * (X 5) * (X 2) * (X 13)⁻¹) 1
  c27 : R 274 ((X 13) * (X 9) * (X 13)⁻¹ * (X 15)⁻¹) 1
  c28 : R 668 ((X 15) * (X 9)⁻¹ * (X 15) * (X 9)⁻¹) j
  c29 : R 144 ((X 11) * (X 4)⁻¹ * (X 18)⁻¹) 1
  c30 : R 213 ((X 7) * (X 6) * (X 19)⁻¹) 1

theorem seed0 : Crest.Bound s.Z ε 0 (letters s 0)⁻¹ (s.ray 3 0 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 3 1 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed1 : Crest.Bound s.Z ε 0 (letters s 1)⁻¹ (s.ray 5 1 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 5 2 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed2 : Crest.Bound s.Z ε 0 (letters s 2)⁻¹ (s.ray 7 1 0 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 7 0 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed3 : Crest.Bound s.Z ε 0 (letters s 3)⁻¹ (s.ray 8 1 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 8 3 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed4 : Crest.Bound s.Z ε 0 (letters s 4)⁻¹ (s.ray 9 0 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 9 2 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed5 : Crest.Bound s.Z ε 0 (letters s 5)⁻¹ (s.ray 10 0 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 10 2 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed6 : Crest.Bound s.Z ε 0 (letters s 6)⁻¹ (s.ray 11 1 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 11 3 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed7 : Crest.Bound s.Z ε 0 (letters s 7)⁻¹ (s.ray 12 2 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 12 1 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed8 : Crest.Bound s.Z ε 0 (letters s 8)⁻¹ (s.ray 13 3 0 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 13 0 3 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed9 : Crest.Bound s.Z ε 0 (letters s 9)⁻¹ (s.ray 14 0 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 14 1 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed10 : Crest.Bound s.Z ε 0 (letters s 10)⁻¹ (s.ray 15 0 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 15 1 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed11 : Crest.Bound s.Z ε 0 (letters s 11)⁻¹ (s.ray 16 0 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 16 2 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed12 : Crest.Bound s.Z ε 0 (letters s 12)⁻¹ (s.ray 37 1 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 37 3 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed13 : Crest.Bound s.Z ε 0 (letters s 13)⁻¹ (s.ray 17 1 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 17 3 1 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed14 : Crest.Bound s.Z ε 0 (letters s 14)⁻¹ (s.ray 46 2 0 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 46 0 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed15 : Crest.Bound s.Z ε 0 (letters s 15)⁻¹ (s.ray 18 2 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 18 3 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed16 : Crest.Bound s.Z ε 0 (letters s 16)⁻¹ (s.ray 19 0 2 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 19 2 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed17 : Crest.Bound s.Z ε 0 (letters s 17)⁻¹ (s.ray 21 0 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 21 1 0 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed18 : Crest.Bound s.Z ε 0 (letters s 18)⁻¹ (s.ray 33 3 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 33 1 3 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed19 : Crest.Bound s.Z ε 0 (letters s 19)⁻¹ (s.ray 41 2 0 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 41 0 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem arc0 : Crest.Bound s.Z ε 333
    ((letters s 10) * (letters s 3) * (letters s 10)⁻¹ * (letters s 0)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 222 (((letters s 10) * (letters s 3))⁻¹) (((s.ray 22 1 2 false) * (s.ray 22 2 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Rill.matchBound ((h22_02 s).ticket (r27_02 s).reverse)) ((h22_12 s).flip.ticket (r19_12 s).reverse))
  have q : Crest.Bound s.Z ε 111 ((letters s 10)⁻¹ * (letters s 0)⁻¹) ((s.ray 22 0 3 false) * (s.ray 22 3 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed10 s) (Lane.forward s (z:=2) e15_13)) (Rill.directly s e15_03 e22_03)) ((h22_13 s).flip.ticket (r28_13 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc1 : Crest.Bound s.Z ε 160
    ((letters s 10) * (letters s 4) * (letters s 10)⁻¹ * (letters s 3)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 145 (((letters s 10) * (letters s 4) * (letters s 10)⁻¹)⁻¹) (((s.ray 23 3 2 false) * (s.ray 23 2 0 false) * (s.ray 23 0 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 10)) (Rill.directly s e15_01.flip e23_01.flip)) (Attempt.Match.mul ((h23_02 s).ticket (r26_02 s).reverse) ((h23_23 s).ticket (r5_23 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 3)⁻¹) ((s.ray 23 1 3 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed3 s) (Rill.directly s e8_13 e23_13))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc2 : Crest.Bound s.Z ε 186
    ((letters s 10) * (letters s 0) * (letters s 10)⁻¹ * (letters s 13)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 171 (((letters s 10) * (letters s 0) * (letters s 10)⁻¹)⁻¹) (((s.ray 24 3 2 false) * (s.ray 24 2 0 false) * (s.ray 24 0 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 10)) (Rill.directly s e15_01.flip e24_01.flip)) (Attempt.Match.mul ((h24_02 s).ticket (r28_02 s).reverse) ((h24_23 s).ticket (r5_23 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 13)⁻¹) ((s.ray 24 1 3 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed13 s) (Rill.directly s e17_13 e24_13))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc3 : Crest.Bound s.Z ε 453
    ((letters s 9) * (letters s 16) * (letters s 9)⁻¹ * (letters s 16)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 349 (((letters s 9) * (letters s 16) * (letters s 9)⁻¹)⁻¹) (((s.ray 25 3 2 false) * (s.ray 25 2 0 false) * (s.ray 25 0 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 9)) (Rill.directly s e14_01.flip e25_01.flip)) (Attempt.Match.mul ((h25_02 s).ticket (r21_02 s).reverse) ((h25_23 s).ticket (r6_23 s).reverse)))
  have q : Crest.Bound s.Z ε 104 ((letters s 16)⁻¹) ((s.ray 25 1 3 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (Rill.passEnd (Rill.passStart (Crest.Bound.trans (seed16 s) (Rill.directly s e19_02 e20_02)) (Lane.forward s (z:=0) e20_01.flip) (mirror_all s 16).inv) (Lane.forward s (z:=0) e20_23)) (Rill.directly s e20_13 e25_13))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc4 : Crest.Bound s.Z ε 241
    ((letters s 1) * (letters s 4) * (letters s 1)⁻¹ * (letters s 5)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 176 (((letters s 1) * (letters s 4))⁻¹) (((s.ray 26 2 3 false) * (s.ray 26 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Rill.matchBound ((h26_13 s).ticket (r26_13 s).reverse)) ((h26_23 s).flip.ticket (r9_23 s).reverse))
  have q : Crest.Bound s.Z ε 65 ((letters s 1)⁻¹ * (letters s 5)⁻¹) ((s.ray 26 1 0 false) * (s.ray 26 0 2 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed1 s) (Lane.forward s (z:=2) e5_02.flip)) (Rill.directly s e5_01.flip e26_01.flip)) ((h26_02 s).ticket (r25_02 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc5 : Crest.Bound s.Z ε 340
    ((letters s 8) * (letters s 0) * (letters s 8)⁻¹ * (letters s 3)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 183 (((letters s 8) * (letters s 0))⁻¹) (((s.ray 27 2 1 false) * (s.ray 27 1 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passStart (seed0 s) (Lane.forward s (z:=1) e3_03.flip) (mirror_all s 0).inv) (Rill.directly s e3_13.flip e27_13.flip)) ((h27_12 s).ticket (r14_12 s).reverse))
  have q : Crest.Bound s.Z ε 157 ((letters s 8)⁻¹ * (letters s 3)⁻¹) ((s.ray 27 3 0 false) * (s.ray 27 0 2 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (seed8 s) (Rill.directly s e13_03.flip e27_03.flip)) ((h27_02 s).ticket (r27_02 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc6 : Crest.Bound s.Z ε 210
    ((letters s 4) * (letters s 5) * (letters s 4)⁻¹ * (letters s 5)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 99 (((letters s 4) * (letters s 5))⁻¹) (((s.ray 28 2 1 false) * (s.ray 28 1 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed5 s) (Lane.forward s (z:=1) e10_12.flip)) (Rill.directly s e10_01 e28_01)) ((h28_12 s).ticket (r15_12 s).reverse))
  have q : Crest.Bound s.Z ε 111 ((letters s 4)⁻¹ * (letters s 5)⁻¹) ((s.ray 28 0 3 false) * (s.ray 28 3 2 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed4 s) (Lane.forward s (z:=0) e9_23)) (Rill.directly s e9_03 e28_03)) ((h28_23 s).flip.ticket (r7_23 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc7 : Crest.Bound s.Z ε 329
    ((letters s 16) * (letters s 16) * (letters s 16) * (letters s 0)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 300 (((letters s 16) * (letters s 16) * (letters s 16))⁻¹) (((s.ray 29 2 1 false) * (s.ray 29 1 3 false) * (s.ray 29 3 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.trans (seed16 s) (Rill.directly s e19_02 e20_02)) (Lane.forward s (z:=0) e20_23)) (Rill.directly s e20_03 e29_03)) (Attempt.Match.mul ((h29_13 s).flip.ticket (r23_13 s).reverse) ((h29_12 s).ticket (r13_12 s).reverse)))
  have q : Crest.Bound s.Z ε 29 ((letters s 0)⁻¹) ((s.ray 29 0 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (Rill.passEnd (seed0 s) (Lane.forward s (z:=1) e3_12)) (Rill.directly s e3_02 e29_02))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc8 : Crest.Bound s.Z ε 312
    ((letters s 0) * (letters s 0) * (letters s 0) * (letters s 17)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 297 (((letters s 0) * (letters s 0) * (letters s 0))⁻¹) (((s.ray 30 1 3 false) * (s.ray 30 3 2 false) * (s.ray 30 2 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed0 s) (Lane.forward s (z:=1) e3_12)) (Rill.directly s e3_02 e30_02)) (Attempt.Match.mul ((h30_23 s).ticket (r8_23 s).reverse) ((h30_13 s).flip.ticket (r28_13 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 17)⁻¹) ((s.ray 30 0 1 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed17 s) (Rill.directly s e21_01 e30_01))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc9 : Crest.Bound s.Z ε 547
    ((letters s 17) * (letters s 16) * (letters s 17) * (letters s 1)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 356 (((letters s 17) * (letters s 16))⁻¹) (((s.ray 31 3 2 false) * (s.ray 31 2 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passStart (Crest.Bound.trans (seed16 s) (Rill.directly s e19_02 e20_02)) (Lane.forward s (z:=0) e20_01.flip) (mirror_all s 16).inv) (Rill.directly s e20_12 e31_12)) ((h31_23 s).ticket (r3_23 s).reverse))
  have q : Crest.Bound s.Z ε 191 ((letters s 17) * (letters s 1)⁻¹) ((s.ray 31 1 0 false) * (s.ray 31 0 3 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 17)) (Rill.directly s e21_01.flip e31_01.flip)) ((h31_03 s).ticket (r17_03 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc10 : Crest.Bound s.Z ε 301
    ((letters s 1) * (letters s 1) * (letters s 1)) 1 := by
  have p : Crest.Bound s.Z ε 14 ((1)⁻¹) (((s.ray 32 1 2 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.blank (Lane.forward s (z:=1) e32_12.flip))
  have q : Crest.Bound s.Z ε 287 ((letters s 1) * (letters s 1) * (letters s 1)) ((s.ray 32 2 3 false) * (s.ray 32 3 0 false) * (s.ray 32 0 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 1)) (Lane.forward s (z:=2) e5_13)) (Rill.directly s e5_23 e32_23)) (Attempt.Match.mul ((h32_03 s).flip.ticket (r17_03 s)) ((h32_01 s).ticket (r9_01 s))))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc, one_mul, mul_one] using eq

theorem arc11 : Crest.Bound s.Z ε 298
    ((letters s 0) * (letters s 4)⁻¹ * (letters s 0)⁻¹ * (letters s 18)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 298 (((letters s 0) * (letters s 4)⁻¹ * (letters s 0)⁻¹)⁻¹) (((s.ray 33 1 0 false) * (s.ray 33 0 2 false) * (s.ray 33 2 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Rill.matchBound ((h33_23 s).flip.ticket (r8_23 s))) (Attempt.Match.mul ((h33_02 s).flip.ticket (r26_02 s)) ((h33_01 s).ticket (r8_01 s).reverse)))
  have q : Crest.Bound s.Z ε 0 ((letters s 18)⁻¹) ((s.ray 33 3 1 false)) := by
    simpa only [mul_assoc] using (seed18 s)
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc12 : Crest.Bound s.Z ε 190
    ((letters s 11) * (letters s 4)⁻¹ * (letters s 11)⁻¹ * (letters s 4)) 1 := by
  have p : Crest.Bound s.Z ε 171 (((letters s 11) * (letters s 4)⁻¹ * (letters s 11)⁻¹)⁻¹) (((s.ray 34 1 0 false) * (s.ray 34 0 3 false) * (s.ray 34 3 2 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 11)) (Lane.back s (z:=1) e16_03)) (Rill.directly s e16_23 e34_23)) (Attempt.Match.mul ((h34_03 s).flip.ticket (r15_03 s)) ((h34_01 s).ticket (r4_01 s).reverse)))
  have q : Crest.Bound s.Z ε 19 ((letters s 4)) ((s.ray 34 2 1 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 4)) (Lane.back s (z:=0) e9_01)) (Rill.directly s e9_12.flip e34_12.flip))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc13 : Crest.Bound s.Z ε 460
    ((letters s 9) * (letters s 3) * (letters s 9)⁻¹ * (letters s 3)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 445 (((letters s 9) * (letters s 3) * (letters s 9)⁻¹)⁻¹) (((s.ray 35 3 2 false) * (s.ray 35 2 0 false) * (s.ray 35 0 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 9)) (Rill.directly s e14_01.flip e35_01.flip)) (Attempt.Match.mul ((h35_02 s).ticket (r27_02 s).reverse) ((h35_23 s).ticket (r6_23 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 3)⁻¹) ((s.ray 35 1 3 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed3 s) (Rill.directly s e8_13 e35_13))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc14 : Crest.Bound s.Z ε 402
    ((letters s 9) * (letters s 4) * (letters s 9)⁻¹ * (letters s 4)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 303 (((letters s 9) * (letters s 4))⁻¹) (((s.ray 36 3 2 false) * (s.ray 36 2 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed4 s) (Rill.directly s e9_02 e36_02)) ((h36_23 s).ticket (r6_23 s).reverse))
  have q : Crest.Bound s.Z ε 99 ((letters s 9)⁻¹ * (letters s 4)⁻¹) ((s.ray 36 0 1 false) * (s.ray 36 1 3 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (seed9 s) (Rill.directly s e14_01 e36_01)) ((h36_13 s).ticket (r26_13 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc15 : Crest.Bound s.Z ε 145
    ((letters s 10) * (letters s 11) * (letters s 10)⁻¹ * (letters s 12)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 145 (((letters s 10) * (letters s 11) * (letters s 10)⁻¹)⁻¹) (((s.ray 37 3 2 false) * (s.ray 37 2 0 false) * (s.ray 37 0 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 10)) (Rill.directly s e15_01.flip e37_01.flip)) (Attempt.Match.mul ((h37_02 s).ticket (r23_02 s).reverse) ((h37_23 s).ticket (r5_23 s).reverse)))
  have q : Crest.Bound s.Z ε 0 ((letters s 12)⁻¹) ((s.ray 37 1 3 false)) := by
    simpa only [mul_assoc] using (seed12 s)
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc16 : Crest.Bound s.Z ε 298
    ((letters s 1) * (letters s 2) * (letters s 1)⁻¹ * (letters s 6)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 191 (((letters s 1) * (letters s 2))⁻¹) (((s.ray 38 3 0 false) * (s.ray 38 0 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed2 s) (Rill.directly s e7_01.flip e38_01.flip)) ((h38_03 s).ticket (r17_03 s).reverse))
  have q : Crest.Bound s.Z ε 107 ((letters s 1)⁻¹ * (letters s 6)⁻¹) ((s.ray 38 1 2 false) * (s.ray 38 2 3 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (seed1 s) (Rill.directly s e5_12 e38_12)) ((h38_23 s).ticket (r11_23 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc17 : Crest.Bound s.Z ε 190
    ((letters s 2) * (letters s 0) * (letters s 2)⁻¹ * (letters s 0)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 19 (((letters s 2))⁻¹) (((s.ray 39 2 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (Rill.passEnd (seed2 s) (Lane.back s (z:=2) e7_02)) (Rill.directly s e7_12 e39_12))
  have q : Crest.Bound s.Z ε 171 ((letters s 0) * (letters s 2)⁻¹ * (letters s 0)⁻¹) ((s.ray 39 1 3 false) * (s.ray 39 3 0 false) * (s.ray 39 0 2 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 0)) (Lane.back s (z:=1) e3_03)) (Rill.directly s e3_13 e39_13)) (Attempt.Match.mul ((h39_03 s).flip.ticket (r16_03 s).reverse) ((h39_02 s).ticket (r28_02 s).reverse)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc18 : Crest.Bound s.Z ε 289
    ((letters s 8) * (letters s 8) * (letters s 1)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 197 (((letters s 8) * (letters s 8))⁻¹) (((s.ray 40 2 0 false) * (s.ray 40 0 3 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed8 s) (Rill.directly s e13_03.flip e40_03.flip)) ((h40_02 s).ticket (r24_02 s).reverse))
  have q : Crest.Bound s.Z ε 92 ((letters s 1)⁻¹) ((s.ray 40 3 2 false)) := by
    simpa only [mul_assoc] using (Rill.matchBound ((h40_23 s).flip.ticket (r9_23 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc19 : Crest.Bound s.Z ε 180
    ((letters s 2) * (letters s 6) * (letters s 2)⁻¹ * (letters s 19)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 85 (((letters s 2) * (letters s 6))⁻¹) (((s.ray 41 0 3 false) * (s.ray 41 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed6 s) (Rill.directly s e11_13 e41_13)) ((h41_03 s).flip.ticket (r16_03 s).reverse))
  have q : Crest.Bound s.Z ε 95 ((letters s 2)⁻¹ * (letters s 19)⁻¹) ((s.ray 41 1 2 false) * (s.ray 41 2 0 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed2 s) (Lane.back s (z:=2) e7_02)) (Rill.directly s e7_12 e41_12)) ((h41_02 s).flip.ticket (r30_02 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc20 : Crest.Bound s.Z ε 379
    ((letters s 8) * (letters s 2) * (letters s 8)⁻¹ * (letters s 7)) 1 := by
  have p : Crest.Bound s.Z ε 364 (((letters s 8) * (letters s 2) * (letters s 8)⁻¹)⁻¹) (((s.ray 42 2 0 false) * (s.ray 42 0 3 false) * (s.ray 42 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passStart (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 8)) (Rill.directly s e13_03 e40_03)) (Lane.forward s (z:=0) e40_01.flip) (mirror_all s 8)) (Rill.directly s e40_13 e42_13)) (Attempt.Match.mul ((h42_03 s).flip.ticket (r16_03 s).reverse) ((h42_02 s).ticket (r24_02 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 7)) ((s.ray 42 1 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 7)) (Rill.directly s e12_12 e42_12))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc21 : Crest.Bound s.Z ε 232
    ((letters s 7) * (letters s 6) * (letters s 7)⁻¹ * (letters s 6)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 223 (((letters s 7) * (letters s 6) * (letters s 7)⁻¹)⁻¹) (((s.ray 43 0 3 false) * (s.ray 43 3 2 false) * (s.ray 43 2 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 7)) (Rill.directly s e12_12 e43_12)) (Attempt.Match.mul ((h43_23 s).ticket (r11_23 s).reverse) ((h43_03 s).flip.ticket (r18_03 s).reverse)))
  have q : Crest.Bound s.Z ε 9 ((letters s 6)⁻¹) ((s.ray 43 1 0 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (Rill.passEnd (seed6 s) (Lane.forward s (z:=1) e11_03.flip)) (Rill.directly s e11_01.flip e43_01.flip))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc22 : Crest.Bound s.Z ε 198
    ((letters s 2) * (letters s 4) * (letters s 2)⁻¹ * (letters s 4)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 183 (((letters s 2) * (letters s 4) * (letters s 2)⁻¹)⁻¹) (((s.ray 44 2 3 false) * (s.ray 44 3 1 false) * (s.ray 44 1 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 2)) (Rill.directly s e7_01 e44_01)) (Attempt.Match.mul ((h44_13 s).ticket (r26_13 s).reverse) ((h44_23 s).flip.ticket (r10_23 s).reverse)))
  have q : Crest.Bound s.Z ε 15 ((letters s 4)⁻¹) ((s.ray 44 0 2 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed4 s) (Rill.directly s e9_02 e44_02))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc23 : Crest.Bound s.Z ε 241
    ((letters s 6) * (letters s 4) * (letters s 6)⁻¹ * (letters s 4)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 162 (((letters s 6) * (letters s 4))⁻¹) (((s.ray 45 3 2 false) * (s.ray 45 2 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Rill.matchBound ((h45_12 s).ticket (r15_12 s).reverse)) ((h45_23 s).ticket (r11_23 s).reverse))
  have q : Crest.Bound s.Z ε 79 ((letters s 6)⁻¹ * (letters s 4)⁻¹) ((s.ray 45 1 0 false) * (s.ray 45 0 3 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed6 s) (Lane.forward s (z:=1) e11_03.flip)) (Rill.directly s e11_01.flip e45_01.flip)) ((h45_03 s).ticket (r15_03 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc24 : Crest.Bound s.Z ε 235
    ((letters s 11)⁻¹ * (letters s 12)⁻¹ * (letters s 5)⁻¹ * (letters s 14)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 235 (((letters s 11)⁻¹ * (letters s 12)⁻¹ * (letters s 5)⁻¹)⁻¹) (((s.ray 46 0 1 false) * (s.ray 46 1 3 false) * (s.ray 46 3 2 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 5)) (Lane.back s (z:=1) e10_03)) (Rill.directly s e10_23 e46_23)) (Attempt.Match.mul ((h46_13 s).flip.ticket (r29_13 s)) ((h46_01 s).flip.ticket (r4_01 s))))
  have q : Crest.Bound s.Z ε 0 ((letters s 14)⁻¹) ((s.ray 46 2 0 false)) := by
    simpa only [mul_assoc] using (seed14 s)
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc25 : Crest.Bound s.Z ε 162
    ((letters s 14) * (letters s 11) * (letters s 12)) 1 := by
  have p : Crest.Bound s.Z ε 9 ((1 * (letters s 14))⁻¹) (((s.ray 47 1 0 false) * (s.ray 47 0 2 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed14 s) (Rill.directly s e46_02.flip e47_02.flip)) (blank s (Lane.back s (z:=0) e47_01)))
  have q : Crest.Bound s.Z ε 153 ((letters s 11) * (letters s 12)) ((s.ray 47 2 3 false) * (s.ray 47 3 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (Crest.Bound.same s.Z ε (letters s 11)) (Lane.back s (z:=1) e16_03)) (Rill.directly s e16_23 e47_23)) ((h47_13 s).flip.ticket (r29_13 s)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc, one_mul, mul_one] using eq

theorem arc26 : Crest.Bound s.Z ε 160
    ((letters s 2)⁻¹ * (letters s 5) * (letters s 2) * (letters s 13)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 145 (((letters s 2)⁻¹ * (letters s 5) * (letters s 2))⁻¹) (((s.ray 48 3 2 false) * (s.ray 48 2 0 false) * (s.ray 48 0 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Crest.Bound.trans (seed2 s) (Rill.directly s e7_01.flip e48_01.flip)) (Attempt.Match.mul ((h48_02 s).ticket (r25_02 s).reverse) ((h48_23 s).ticket (r10_23 s))))
  have q : Crest.Bound s.Z ε 15 ((letters s 13)⁻¹) ((s.ray 48 1 3 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed13 s) (Rill.directly s e17_13 e48_13))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc27 : Crest.Bound s.Z ε 274
    ((letters s 13) * (letters s 9) * (letters s 13)⁻¹ * (letters s 15)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 15 (((letters s 13))⁻¹) (((s.ray 49 3 1 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (seed13 s) (Rill.directly s e17_13 e49_13))
  have q : Crest.Bound s.Z ε 259 ((letters s 9) * (letters s 13)⁻¹ * (letters s 15)⁻¹) ((s.ray 49 1 0 false) * (s.ray 49 0 2 false) * (s.ray 49 2 3 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Crest.Bound.same s.Z ε (letters s 9)) (Rill.directly s e14_01.flip e49_01.flip)) (Attempt.Match.mul ((h49_02 s).ticket (r22_02 s).reverse) ((h49_23 s).ticket (r12_23 s).reverse)))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc29 : Crest.Bound s.Z ε 144
    ((letters s 11) * (letters s 4)⁻¹ * (letters s 18)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 29 (((letters s 11))⁻¹) (((s.ray 34 1 0 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Crest.Bound.trans (Rill.passEnd (seed11 s) (Lane.forward s (z:=1) e16_12.flip)) (Rill.directly s e16_01 e34_01))
  have q : Crest.Bound s.Z ε 115 ((letters s 4)⁻¹ * (letters s 18)⁻¹) ((s.ray 34 0 3 false) * (s.ray 34 3 1 false)) := by
    simpa only [mul_assoc] using (Rill.join (Crest.Bound.trans (Rill.passEnd (seed4 s) (Lane.forward s (z:=0) e9_23)) (Rill.directly s e9_03 e34_03)) ((h34_13 s).flip.ticket (r25_13 s).reverse))
  have eq := Rill.closeLoop p q (by
    simp only [Attempt.ray_chain, Attempt.ray_cycle, Bool.xor_false, twist, if_false, Bool.false_eq_true])
  simpa only [mul_assoc] using eq

theorem arc30 : Crest.Bound s.Z ε 213
    ((letters s 7) * (letters s 6) * (letters s 19)⁻¹) 1 := by
  have p : Crest.Bound s.Z ε 208 (((letters s 7) * (letters s 6))⁻¹) (((s.ray 43 0 3 false) * (s.ray 43 3 2 false))⁻¹) := by
    simpa only [_root_.mul_inv_rev, Attempt.ray_inv, inv_inv, inv_one, mul_assoc] using (Rill.join (Rill.matchBound ((h43_23 s).ticket (r11_23 s).reverse)) ((h43_03 s).flip.ticket (r18_03 s).reverse))
  have q : Crest.Bound s.Z ε 5 ((letters s 19)⁻¹) ((s.ray 43 2 0 false)) := by
    simpa only [mul_assoc] using (Crest.Bound.trans (seed19 s) (Rill.directly s e41_02.flip e43_02.flip))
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
  · exact arc27 s
  · exact LaneBraid.walk28 s
  · exact arc29 s
  · exact arc30 s

#print axioms small

end
end MIPStar.Connes.Phase3Gap.RillBraid

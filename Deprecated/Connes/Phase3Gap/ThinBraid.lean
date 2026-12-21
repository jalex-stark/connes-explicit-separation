import Deprecated.Connes.Phase3Gap.FlowBraidLinks
import Connes.Braid.Vector
import Deprecated.Connes.Sail.Lift
import Deprecated.Connes.Arch.Program

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.ThinBraid
open FlowBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem blank {x : Fin 51} {i j : I} {z : J} (e : table.Edge x (table.Y z) i j false) :
    Attempt.Match s.Z ε 200 1 (s.ray x i j false) := by
  refine ⟨1,0,200*ε+0,Step.one _,AtVec.to_step (s.clear e) (Step.one _),?_⟩
  push_cast
  linarith

theorem walk0 : Crest.Bound s.Z (charge ε) 16
    ((letters s 10) * (letters s 3) * (letters s 10)⁻¹ * (letters s 0)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h22_12 s).ticket (r19_12 s))
    ((h22_02 s).flip.ticket (r27_02 s))
    ((h22_03 s).ticket (r19_03 s).reverse)
    ((h22_13 s).flip.ticket (r28_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk1 : Crest.Bound s.Z (charge ε) 16
    ((letters s 10) * (letters s 4) * (letters s 10)⁻¹ * (letters s 3)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h23_23 s).flip.ticket (r5_23 s))
    ((h23_02 s).flip.ticket (r26_02 s))
    ((h23_01 s).ticket (r5_01 s).reverse)
    ((h23_13 s).ticket (r27_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk2 : Crest.Bound s.Z (charge ε) 16
    ((letters s 10) * (letters s 0) * (letters s 10)⁻¹ * (letters s 13)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h24_23 s).flip.ticket (r5_23 s))
    ((h24_02 s).flip.ticket (r28_02 s))
    ((h24_01 s).ticket (r5_01 s).reverse)
    ((h24_13 s).ticket (r22_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk3 : Crest.Bound s.Z (charge ε) 16
    ((letters s 9) * (letters s 16) * (letters s 9)⁻¹ * (letters s 16)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h25_23 s).flip.ticket (r6_23 s))
    ((h25_02 s).flip.ticket (r21_02 s))
    ((h25_01 s).ticket (r6_01 s).reverse)
    ((h25_13 s).ticket (r21_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk4 : Crest.Bound s.Z (charge ε) 16
    ((letters s 1) * (letters s 4) * (letters s 1)⁻¹ * (letters s 5)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h26_23 s).ticket (r9_23 s))
    ((h26_13 s).flip.ticket (r26_13 s))
    ((h26_01 s).flip.ticket (r9_01 s).reverse)
    ((h26_02 s).ticket (r25_02 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk5 : Crest.Bound s.Z (charge ε) 16
    ((letters s 8) * (letters s 0) * (letters s 8)⁻¹ * (letters s 3)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h27_12 s).flip.ticket (r14_12 s))
    ((h27_13 s).ticket (r28_13 s))
    ((h27_03 s).flip.ticket (r14_03 s).reverse)
    ((h27_02 s).ticket (r27_02 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk6 : Crest.Bound s.Z (charge ε) 16
    ((letters s 4) * (letters s 5) * (letters s 4)⁻¹ * (letters s 5)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h28_12 s).flip.ticket (r15_12 s))
    ((h28_01 s).flip.ticket (r7_01 s))
    ((h28_03 s).ticket (r15_03 s).reverse)
    ((h28_23 s).flip.ticket (r7_23 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk7 : Crest.Bound s.Z (charge ε) 16
    ((letters s 16) * (letters s 16) * (letters s 16) * (letters s 0)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h29_12 s).flip.ticket (r13_12 s))
    ((h29_13 s).ticket (r23_13 s))
    ((h29_03 s).flip.ticket (r13_03 s))
    ((h29_02 s).ticket (r28_02 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk8 : Crest.Bound s.Z (charge ε) 16
    ((letters s 0) * (letters s 0) * (letters s 0) * (letters s 17)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h30_13 s).ticket (r28_13 s))
    ((h30_23 s).flip.ticket (r8_23 s))
    ((h30_02 s).flip.ticket (r28_02 s))
    ((h30_01 s).ticket (r3_01 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk9 : Crest.Bound s.Z (charge ε) 16
    ((letters s 17) * (letters s 16) * (letters s 17) * (letters s 1)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h31_23 s).flip.ticket (r3_23 s))
    ((h31_12 s).flip.ticket (r13_12 s))
    ((h31_01 s).flip.ticket (r3_01 s))
    ((h31_03 s).ticket (r17_03 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk10 : Crest.Bound s.Z (charge ε) 16
    ((letters s 1) * (letters s 1) * (letters s 1)) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    (blank s (z:=1) e32_12)
    ((h32_23 s).ticket (r9_23 s))
    ((h32_03 s).flip.ticket (r17_03 s))
    ((h32_01 s).ticket (r9_01 s))
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  simpa only [one_mul,mul_one] using e

theorem walk11 : Crest.Bound s.Z (charge ε) 16
    ((letters s 0) * (letters s 4)⁻¹ * (letters s 0)⁻¹ * (letters s 18)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h33_01 s).flip.ticket (r8_01 s))
    ((h33_02 s).ticket (r26_02 s).reverse)
    ((h33_23 s).ticket (r8_23 s).reverse)
    ((h33_13 s).flip.ticket (r25_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk12 : Crest.Bound s.Z (charge ε) 16
    ((letters s 11) * (letters s 4)⁻¹ * (letters s 11)⁻¹ * (letters s 4)) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h34_01 s).flip.ticket (r4_01 s))
    ((h34_03 s).ticket (r15_03 s).reverse)
    ((h34_23 s).flip.ticket (r4_23 s).reverse)
    ((h34_12 s).flip.ticket (r15_12 s))
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk13 : Crest.Bound s.Z (charge ε) 16
    ((letters s 9) * (letters s 3) * (letters s 9)⁻¹ * (letters s 3)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h35_23 s).flip.ticket (r6_23 s))
    ((h35_02 s).flip.ticket (r27_02 s))
    ((h35_01 s).ticket (r6_01 s).reverse)
    ((h35_13 s).ticket (r27_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk14 : Crest.Bound s.Z (charge ε) 16
    ((letters s 9) * (letters s 4) * (letters s 9)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h36_23 s).flip.ticket (r6_23 s))
    ((h36_02 s).flip.ticket (r26_02 s))
    ((h36_01 s).ticket (r6_01 s).reverse)
    ((h36_13 s).ticket (r26_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk15 : Crest.Bound s.Z (charge ε) 16
    ((letters s 10) * (letters s 11) * (letters s 10)⁻¹ * (letters s 12)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h37_23 s).flip.ticket (r5_23 s))
    ((h37_02 s).flip.ticket (r23_02 s))
    ((h37_01 s).ticket (r5_01 s).reverse)
    ((h37_13 s).ticket (r29_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk16 : Crest.Bound s.Z (charge ε) 16
    ((letters s 1) * (letters s 2) * (letters s 1)⁻¹ * (letters s 6)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h38_03 s).flip.ticket (r17_03 s))
    ((h38_01 s).ticket (r10_01 s))
    ((h38_12 s).ticket (r17_12 s).reverse)
    ((h38_23 s).ticket (r11_23 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk17 : Crest.Bound s.Z (charge ε) 16
    ((letters s 2) * (letters s 0) * (letters s 2)⁻¹ * (letters s 0)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h39_12 s).flip.ticket (r16_12 s))
    ((h39_13 s).ticket (r28_13 s))
    ((h39_03 s).flip.ticket (r16_03 s).reverse)
    ((h39_02 s).ticket (r28_02 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk18 : Crest.Bound s.Z (charge ε) 16
    ((letters s 8) * (letters s 8) * (letters s 1)⁻¹) 1 := by
  have e := Attempt.ticket3 (t:=26304) s.pos
    ((h40_02 s).flip.ticket (r24_02 s))
    ((h40_03 s).ticket (r14_03 s))
    ((h40_23 s).flip.ticket (r9_23 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk19 : Crest.Bound s.Z (charge ε) 16
    ((letters s 2) * (letters s 6) * (letters s 2)⁻¹ * (letters s 19)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h41_03 s).ticket (r16_03 s))
    ((h41_13 s).flip.ticket (r30_13 s))
    ((h41_12 s).ticket (r16_12 s).reverse)
    ((h41_02 s).flip.ticket (r30_02 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk20 : Crest.Bound s.Z (charge ε) 16
    ((letters s 8) * (letters s 2) * (letters s 8)⁻¹ * (letters s 7)) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h42_02 s).flip.ticket (r24_02 s))
    ((h42_03 s).ticket (r16_03 s))
    ((h42_13 s).flip.ticket (r24_13 s).reverse)
    ((h42_12 s).ticket (r18_12 s))
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk21 : Crest.Bound s.Z (charge ε) 16
    ((letters s 7) * (letters s 6) * (letters s 7)⁻¹ * (letters s 6)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h43_03 s).ticket (r18_03 s))
    ((h43_23 s).flip.ticket (r11_23 s))
    ((h43_12 s).flip.ticket (r18_12 s).reverse)
    ((h43_01 s).flip.ticket (r11_01 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk22 : Crest.Bound s.Z (charge ε) 16
    ((letters s 2) * (letters s 4) * (letters s 2)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h44_23 s).ticket (r10_23 s))
    ((h44_13 s).flip.ticket (r26_13 s))
    ((h44_01 s).flip.ticket (r10_01 s).reverse)
    ((h44_02 s).ticket (r26_02 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk23 : Crest.Bound s.Z (charge ε) 16
    ((letters s 6) * (letters s 4) * (letters s 6)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h45_23 s).flip.ticket (r11_23 s))
    ((h45_12 s).flip.ticket (r15_12 s))
    ((h45_01 s).flip.ticket (r11_01 s).reverse)
    ((h45_03 s).ticket (r15_03 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk24 : Crest.Bound s.Z (charge ε) 16
    ((letters s 11)⁻¹ * (letters s 12)⁻¹ * (letters s 5)⁻¹ * (letters s 14)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h46_01 s).ticket (r4_01 s).reverse)
    ((h46_13 s).ticket (r29_13 s).reverse)
    ((h46_23 s).flip.ticket (r7_23 s).reverse)
    ((h46_02 s).flip.ticket (r29_02 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk25 : Crest.Bound s.Z (charge ε) 16
    ((letters s 14) * (letters s 11) * (letters s 12)) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    (blank s (z:=0) e47_01.flip)
    ((h47_02 s).ticket (r29_02 s))
    ((h47_23 s).ticket (r4_23 s))
    ((h47_13 s).flip.ticket (r29_13 s))
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  simpa only [one_mul,mul_one] using e

theorem walk26 : Crest.Bound s.Z (charge ε) 16
    ((letters s 2)⁻¹ * (letters s 5) * (letters s 2) * (letters s 13)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h48_23 s).flip.ticket (r10_23 s).reverse)
    ((h48_02 s).flip.ticket (r25_02 s))
    ((h48_01 s).ticket (r10_01 s))
    ((h48_13 s).ticket (r22_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk27 : Crest.Bound s.Z (charge ε) 16
    ((letters s 13) * (letters s 9) * (letters s 13)⁻¹ * (letters s 15)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h49_13 s).flip.ticket (r22_13 s))
    ((h49_01 s).flip.ticket (r6_01 s))
    ((h49_02 s).ticket (r22_02 s).reverse)
    ((h49_23 s).ticket (r12_23 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk28 : Crest.Bound s.Z (charge ε) 16
    ((letters s 15) * (letters s 9)⁻¹ * (letters s 15) * (letters s 9)⁻¹) (-1) := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h50_12 s).ticket (r20_12 s))
    ((h50_23 s).ticket (r6_23 s).reverse)
    ((h50_03 s).flip.ticket (r20_03 s))
    ((h50_01 s).ticket (r6_01 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk29 : Crest.Bound s.Z (charge ε) 16
    ((letters s 11) * (letters s 4)⁻¹ * (letters s 18)⁻¹) 1 := by
  have e := Attempt.ticket3 (t:=26304) s.pos
    ((h34_01 s).flip.ticket (r4_01 s))
    ((h34_03 s).ticket (r15_03 s).reverse)
    ((h34_13 s).flip.ticket (r25_13 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem walk30 : Crest.Bound s.Z (charge ε) 16
    ((letters s 7) * (letters s 6) * (letters s 19)⁻¹) 1 := by
  have e := Attempt.ticket3 (t:=26304) s.pos
    ((h43_03 s).ticket (r18_03 s))
    ((h43_23 s).flip.ticket (r11_23 s))
    ((h43_02 s).flip.ticket (r30_02 s).reverse)
    (by decide)
  unfold Crest.Bound charge
  rw [← mul_assoc,show ((16:ℕ):ℝ)*((1644:ℕ):ℝ) = ((26304:ℕ):ℝ) by norm_num]
  exact e

theorem small : Braid.Rows (Crest.Bound s.Z (charge ε) 16) (letters s) (-1) := by
  constructor
  · exact walk0 s
  · exact walk1 s
  · exact walk2 s
  · exact walk3 s
  · exact walk4 s
  · exact walk5 s
  · exact walk6 s
  · exact walk7 s
  · exact walk8 s
  · exact walk9 s
  · exact walk10 s
  · exact walk11 s
  · exact walk12 s
  · exact walk13 s
  · exact walk14 s
  · exact walk15 s
  · exact walk16 s
  · exact walk17 s
  · exact walk18 s
  · exact walk19 s
  · exact walk20 s
  · exact walk21 s
  · exact walk22 s
  · exact walk23 s
  · exact walk24 s
  · exact walk25 s
  · exact walk26 s
  · exact walk27 s
  · exact walk28 s
  · exact walk29 s
  · exact walk30 s

end
end MIPStar.Connes.Phase3Gap.ThinBraid

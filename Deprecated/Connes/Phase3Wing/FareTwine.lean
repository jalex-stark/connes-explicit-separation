import Deprecated.Connes.Phase3Wing.FlowLinks
import Connes.Twine.Vector
import Deprecated.Connes.Sail.Lift
import Deprecated.Connes.Arch.Program

/-! Same Twine.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Wing.FareTwine
open Flow
open Square Win Twine.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

variable {G : Type} [Group G]

structure Inputs (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop where
  c0 : R 5112 ((X 10) * (X 3) * (X 10)⁻¹ * (X 0)⁻¹) 1
  c1 : R 3488 ((X 10) * (X 4) * (X 10)⁻¹ * (X 3)⁻¹) 1
  c2 : R 3488 ((X 10) * (X 0) * (X 10)⁻¹ * (X 13)⁻¹) 1
  c3 : R 3664 ((X 9) * (X 16) * (X 9)⁻¹ * (X 16)⁻¹) 1
  c4 : R 12592 ((X 1) * (X 4) * (X 1)⁻¹ * (X 5)⁻¹) 1
  c5 : R 4872 ((X 8) * (X 3) * (X 8)⁻¹ * (X 0)) 1
  c6 : R 11184 ((X 4) * (X 13) * (X 4)⁻¹ * (X 13)⁻¹) 1
  c7 : R 5112 ((X 16) * (X 16) * (X 16) * (X 0)) 1
  c8 : R 6144 ((X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * (X 17)⁻¹) 1
  c9 : R 15504 ((X 17) * (X 16) * (X 17) * (X 1)⁻¹) 1
  c10 : R 6624 ((X 8) * (X 1) * (X 8) * (X 1)) 1
  c11 : R 4528 ((X 4) * (X 0) * (X 4)⁻¹ * (X 18)⁻¹) 1
  c12 : R 3904 ((X 0) * (X 11) * (X 0)⁻¹ * (X 11)⁻¹) 1
  c13 : R 3664 ((X 9) * (X 3) * (X 9)⁻¹ * (X 3)⁻¹) 1
  c14 : R 7240 ((X 9) * (X 4) * (X 9)⁻¹ * (X 4)⁻¹) 1
  c15 : R 5096 ((X 10) * (X 11) * (X 10)⁻¹ * (X 12)⁻¹) 1
  c16 : R 2608 ((X 8) * (X 7) * (X 8)⁻¹ * (X 6)) 1
  c17 : R 3904 ((X 7) * (X 0) * (X 7)⁻¹ * (X 0)⁻¹) 1
  c18 : R 2640 ((X 8) * (X 8) * (X 1)⁻¹) 1
  c19 : R 8688 ((X 2) * (X 6) * (X 2)⁻¹ * (X 19)⁻¹) 1
  c20 : R 3896 ((X 8) * (X 2) * (X 8)⁻¹ * (X 7)) 1
  c21 : R 3664 ((X 7) * (X 19)⁻¹ * (X 7)⁻¹ * (X 19)) 1
  c22 : R 13320 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c23 : R 5104 ((X 19) * (X 4) * (X 19)⁻¹ * (X 4)⁻¹) 1
  c24 : R 7928 ((X 11) * (X 12) * (X 11)⁻¹ * (X 14)⁻¹) 1
  c25 : R 9384 ((X 14) * (X 12)⁻¹ * (X 5)⁻¹) 1
  c26 : R 12768 ((X 2)⁻¹ * (X 5) * (X 2) * (X 13)⁻¹) 1
  c27 : R 13184 ((X 13) * (X 9) * (X 13)⁻¹ * (X 15)⁻¹) 1
  c28 : R 26304 ((X 15) * (X 9)⁻¹ * (X 15) * (X 9)⁻¹) j
  c29 : R 2760 ((X 0) * (X 11) * (X 18)⁻¹) 1
  c30 : R 2400 ((X 7) * (X 19)⁻¹ * (X 6)) 1

def fee : Fin 20 → ℕ
  | 0 => 164
  | 1 => 364
  | 2 => 604
  | 3 => 164
  | 4 => 324
  | 5 => 1884
  | 6 => 284
  | 7 => 164
  | 8 => 164
  | 9 => 164
  | 10 => 164
  | 11 => 164
  | 12 => 804
  | 13 => 604
  | 14 => 1904
  | 15 => 2004
  | 16 => 164
  | 17 => 1004
  | 18 => 404
  | _ => 164

theorem mirror_all : ∀ i, Crest.Moves s.Z ε (fee i) (letters s i) (partners s i) := by
  intro i
  fin_cases i
  · exact ((h3_03 s))
  · exact ((h5_23 s).flip)
  · exact ((h6_02 s))
  · exact ((h7_13 s).flip)
  · exact ((h8_02 s).flip)
  · exact ((h28_03 s))
  · exact ((h40_12 s))
  · exact ((h9_03 s).flip)
  · exact ((h10_01 s).flip)
  · exact ((h12_02 s).flip)
  · exact ((h13_01 s).flip)
  · exact ((h15_12 s).flip)
  · exact ((h39_13 s).flip)
  · exact ((h17_12 s).flip)
  · exact ((h48_02 s))
  · exact ((h18_02 s).flip)
  · exact ((h19_23 s).flip)
  · exact ((h21_03 s).flip)
  · exact ((h35_12 s).flip)
  · exact ((h22_03 s).flip)

theorem blank {x : Fin 53} {i j : I} {z : J} (e : table.Edge x (table.Y z) i j false) :
    Attempt.Match s.Z ε 200 1 (s.ray x i j false) := by
  refine ⟨1,0,200*ε+0,Step.one _,AtVec.to_step (s.clear e) (Step.one _),?_⟩
  push_cast
  linarith

theorem walk0 : Crest.Bound s.Z ε 5112
    ((letters s 10) * (letters s 3) * (letters s 10)⁻¹ * (letters s 0)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=5112) s.pos
    ((h24_13 s).ticket (r24_13 s))
    ((h24_03 s).flip.ticket (r14_03 s))
    ((h24_02 s).ticket (r24_02 s).reverse)
    ((h24_12 s).flip.ticket (r15_12 s).reverse)
    (by decide)
  exact e

theorem walk1 : Crest.Bound s.Z ε 3488
    ((letters s 10) * (letters s 4) * (letters s 10)⁻¹ * (letters s 3)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=3488) s.pos
    ((h25_23 s).flip.ticket (r4_23 s))
    ((h25_02 s).flip.ticket (r28_02 s))
    ((h25_01 s).ticket (r4_01 s).reverse)
    ((h25_13 s).ticket (r31_13 s).reverse)
    (by decide)
  exact e

theorem walk2 : Crest.Bound s.Z ε 3488
    ((letters s 10) * (letters s 0) * (letters s 10)⁻¹ * (letters s 13)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=3488) s.pos
    ((h26_02 s).flip.ticket (r24_02 s))
    ((h26_03 s).ticket (r11_03 s))
    ((h26_13 s).flip.ticket (r24_13 s).reverse)
    ((h26_12 s).ticket (r12_12 s).reverse)
    (by decide)
  exact e

theorem walk3 : Crest.Bound s.Z ε 3664
    ((letters s 9) * (letters s 16) * (letters s 9)⁻¹ * (letters s 16)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=3664) s.pos
    ((h27_13 s).ticket (r25_13 s))
    ((h27_03 s).flip.ticket (r19_03 s))
    ((h27_02 s).ticket (r25_02 s).reverse)
    ((h27_12 s).flip.ticket (r19_12 s).reverse)
    (by decide)
  exact e

theorem walk4 : Crest.Bound s.Z ε 12592
    ((letters s 1) * (letters s 4) * (letters s 1)⁻¹ * (letters s 5)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=12592) s.pos
    ((h28_01 s).ticket (r8_01 s))
    ((h28_12 s).ticket (r16_12 s))
    ((h28_23 s).ticket (r8_23 s).reverse)
    ((h28_03 s).flip.ticket (r15_03 s).reverse)
    (by decide)
  exact e

theorem walk5 : Crest.Bound s.Z ε 4872
    ((letters s 8) * (letters s 3) * (letters s 8)⁻¹ * (letters s 0)) 1 := by
  have e := Attempt.ticket4 (t:=4872) s.pos
    ((h29_23 s).ticket (r6_23 s))
    ((h29_03 s).flip.ticket (r14_03 s))
    ((h29_01 s).ticket (r6_01 s).reverse)
    ((h29_12 s).ticket (r15_12 s))
    (by decide)
  exact e

theorem walk6 : Crest.Bound s.Z ε 11184
    ((letters s 4) * (letters s 13) * (letters s 4)⁻¹ * (letters s 13)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=11184) s.pos
    ((h30_02 s).flip.ticket (r28_02 s))
    ((h30_03 s).ticket (r12_03 s))
    ((h30_13 s).flip.ticket (r28_13 s).reverse)
    ((h30_12 s).ticket (r12_12 s).reverse)
    (by decide)
  exact e

theorem walk7 : Crest.Bound s.Z ε 5112
    ((letters s 16) * (letters s 16) * (letters s 16) * (letters s 0)) 1 := by
  have e := Attempt.ticket4 (t:=5112) s.pos
    ((h31_03 s).flip.ticket (r19_03 s))
    ((h31_01 s).ticket (r9_01 s))
    ((h31_12 s).ticket (r19_12 s))
    ((h31_23 s).ticket (r7_23 s))
    (by decide)
  exact e

theorem walk8 : Crest.Bound s.Z ε 6144
    ((letters s 0)⁻¹ * (letters s 0)⁻¹ * (letters s 0)⁻¹ * (letters s 17)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=6144) s.pos
    ((h32_23 s).flip.ticket (r7_23 s).reverse)
    ((h32_12 s).flip.ticket (r15_12 s).reverse)
    ((h32_01 s).flip.ticket (r7_01 s).reverse)
    ((h32_03 s).ticket (r20_03 s).reverse)
    (by decide)
  exact e

theorem walk9 : Crest.Bound s.Z ε 15504
    ((letters s 17) * (letters s 16) * (letters s 17) * (letters s 1)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=15504) s.pos
    ((h33_03 s).flip.ticket (r20_03 s))
    ((h33_01 s).ticket (r9_01 s))
    ((h33_12 s).ticket (r20_12 s))
    ((h33_23 s).ticket (r8_23 s).reverse)
    (by decide)
  exact e

theorem walk10 : Crest.Bound s.Z ε 6624
    ((letters s 8) * (letters s 1) * (letters s 8) * (letters s 1)) 1 := by
  have e := Attempt.ticket4 (t:=6624) s.pos
    ((h34_02 s).flip.ticket (r26_02 s))
    ((h34_01 s).ticket (r8_01 s))
    ((h34_13 s).ticket (r26_13 s))
    ((h34_23 s).flip.ticket (r8_23 s))
    (by decide)
  exact e

theorem walk11 : Crest.Bound s.Z ε 4528
    ((letters s 4) * (letters s 0) * (letters s 4)⁻¹ * (letters s 18)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=4528) s.pos
    ((h35_02 s).flip.ticket (r28_02 s))
    ((h35_03 s).ticket (r11_03 s))
    ((h35_13 s).flip.ticket (r28_13 s).reverse)
    ((h35_12 s).ticket (r11_12 s).reverse)
    (by decide)
  exact e

theorem walk12 : Crest.Bound s.Z ε 3904
    ((letters s 0) * (letters s 11) * (letters s 0)⁻¹ * (letters s 11)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=3904) s.pos
    ((h36_23 s).ticket (r7_23 s))
    ((h36_13 s).flip.ticket (r23_13 s))
    ((h36_01 s).flip.ticket (r7_01 s).reverse)
    ((h36_02 s).ticket (r23_02 s).reverse)
    (by decide)
  exact e

theorem walk13 : Crest.Bound s.Z ε 3664
    ((letters s 9) * (letters s 3) * (letters s 9)⁻¹ * (letters s 3)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=3664) s.pos
    ((h37_23 s).ticket (r5_23 s))
    ((h37_03 s).flip.ticket (r14_03 s))
    ((h37_01 s).ticket (r5_01 s).reverse)
    ((h37_12 s).ticket (r14_12 s).reverse)
    (by decide)
  exact e

theorem walk14 : Crest.Bound s.Z ε 7240
    ((letters s 9) * (letters s 4) * (letters s 9)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=7240) s.pos
    ((h38_13 s).ticket (r25_13 s))
    ((h38_03 s).flip.ticket (r16_03 s))
    ((h38_02 s).ticket (r25_02 s).reverse)
    ((h38_12 s).flip.ticket (r16_12 s).reverse)
    (by decide)
  exact e

theorem walk15 : Crest.Bound s.Z ε 5096
    ((letters s 10) * (letters s 11) * (letters s 10)⁻¹ * (letters s 12)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=5096) s.pos
    ((h39_23 s).flip.ticket (r4_23 s))
    ((h39_02 s).flip.ticket (r23_02 s))
    ((h39_01 s).ticket (r4_01 s).reverse)
    ((h39_13 s).ticket (r30_13 s).reverse)
    (by decide)
  exact e

theorem walk16 : Crest.Bound s.Z ε 2608
    ((letters s 8) * (letters s 7) * (letters s 8)⁻¹ * (letters s 6)) 1 := by
  have e := Attempt.ticket4 (t:=2608) s.pos
    ((h40_23 s).ticket (r6_23 s))
    ((h40_03 s).flip.ticket (r17_03 s))
    ((h40_01 s).ticket (r6_01 s).reverse)
    ((h40_12 s).ticket (r17_12 s))
    (by decide)
  exact e

theorem walk17 : Crest.Bound s.Z ε 3904
    ((letters s 7) * (letters s 0) * (letters s 7)⁻¹ * (letters s 0)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=3904) s.pos
    ((h41_02 s).flip.ticket (r27_02 s))
    ((h41_01 s).ticket (r7_01 s))
    ((h41_13 s).ticket (r27_13 s).reverse)
    ((h41_23 s).flip.ticket (r7_23 s).reverse)
    (by decide)
  exact e

theorem walk18 : Crest.Bound s.Z ε 2640
    ((letters s 8) * (letters s 8) * (letters s 1)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=2640) s.pos
    ((h42_03 s).flip.ticket (r18_03 s))
    (blank s (z:=0) e42_01)
    ((h42_12 s).ticket (r18_12 s))
    ((h42_23 s).ticket (r8_23 s).reverse)
    (by decide)
  simpa only [one_mul,mul_one] using e

theorem walk19 : Crest.Bound s.Z ε 8688
    ((letters s 2) * (letters s 6) * (letters s 2)⁻¹ * (letters s 19)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=8688) s.pos
    ((h43_13 s).flip.ticket (r29_13 s))
    ((h43_12 s).ticket (r17_12 s))
    ((h43_02 s).flip.ticket (r29_02 s).reverse)
    ((h43_03 s).ticket (r21_03 s).reverse)
    (by decide)
  exact e

theorem walk20 : Crest.Bound s.Z ε 3896
    ((letters s 8) * (letters s 2) * (letters s 8)⁻¹ * (letters s 7)) 1 := by
  have e := Attempt.ticket4 (t:=3896) s.pos
    ((h44_01 s).flip.ticket (r6_01 s))
    ((h44_02 s).ticket (r29_02 s))
    ((h44_23 s).ticket (r10_23 s).reverse)
    ((h44_13 s).flip.ticket (r27_13 s))
    (by decide)
  exact e

theorem walk21 : Crest.Bound s.Z ε 3664
    ((letters s 7) * (letters s 19)⁻¹ * (letters s 7)⁻¹ * (letters s 19)) 1 := by
  have e := Attempt.ticket4 (t:=3664) s.pos
    ((h45_02 s).flip.ticket (r27_02 s))
    ((h45_01 s).ticket (r3_01 s).reverse)
    ((h45_13 s).ticket (r27_13 s).reverse)
    ((h45_23 s).flip.ticket (r3_23 s))
    (by decide)
  exact e

theorem walk22 : Crest.Bound s.Z ε 13320
    ((letters s 2) * (letters s 4) * (letters s 2)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=13320) s.pos
    ((h46_13 s).flip.ticket (r29_13 s))
    ((h46_12 s).ticket (r16_12 s))
    ((h46_02 s).flip.ticket (r29_02 s).reverse)
    ((h46_03 s).ticket (r16_03 s).reverse)
    (by decide)
  exact e

theorem walk23 : Crest.Bound s.Z ε 5104
    ((letters s 19) * (letters s 4) * (letters s 19)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=5104) s.pos
    ((h47_12 s).ticket (r21_12 s))
    ((h47_02 s).flip.ticket (r28_02 s))
    ((h47_03 s).ticket (r21_03 s).reverse)
    ((h47_13 s).flip.ticket (r28_13 s).reverse)
    (by decide)
  exact e

theorem walk24 : Crest.Bound s.Z ε 7928
    ((letters s 11) * (letters s 12) * (letters s 11)⁻¹ * (letters s 14)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=7928) s.pos
    ((h48_03 s).ticket (r13_03 s))
    ((h48_13 s).flip.ticket (r30_13 s))
    ((h48_12 s).ticket (r13_12 s).reverse)
    ((h48_02 s).flip.ticket (r30_02 s).reverse)
    (by decide)
  exact e

theorem walk25 : Crest.Bound s.Z ε 9384
    ((letters s 14) * (letters s 12)⁻¹ * (letters s 5)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=9384) s.pos
    ((h49_02 s).ticket (r30_02 s))
    (blank s (z:=1) e49_12.flip)
    ((h49_13 s).ticket (r30_13 s).reverse)
    ((h49_03 s).flip.ticket (r15_03 s).reverse)
    (by decide)
  simpa only [one_mul,mul_one] using e

theorem walk26 : Crest.Bound s.Z ε 12768
    ((letters s 2)⁻¹ * (letters s 5) * (letters s 2) * (letters s 13)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=12768) s.pos
    ((h50_02 s).flip.ticket (r29_02 s).reverse)
    ((h50_03 s).ticket (r15_03 s))
    ((h50_13 s).flip.ticket (r29_13 s))
    ((h50_12 s).ticket (r12_12 s).reverse)
    (by decide)
  exact e

theorem walk27 : Crest.Bound s.Z ε 13184
    ((letters s 13) * (letters s 9) * (letters s 13)⁻¹ * (letters s 15)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=13184) s.pos
    ((h51_12 s).flip.ticket (r12_12 s))
    ((h51_13 s).ticket (r25_13 s))
    ((h51_03 s).flip.ticket (r12_03 s).reverse)
    ((h51_02 s).ticket (r22_02 s).reverse)
    (by decide)
  exact e

theorem walk28 : Crest.Bound s.Z ε 26304
    ((letters s 15) * (letters s 9)⁻¹ * (letters s 15) * (letters s 9)⁻¹) (-1) := by
  have e := Attempt.ticket4 (t:=26304) s.pos
    ((h52_02 s).flip.ticket (r22_02 s))
    ((h52_01 s).ticket (r5_01 s).reverse)
    ((h52_13 s).ticket (r22_13 s))
    ((h52_23 s).flip.ticket (r5_23 s).reverse)
    (by decide)
  exact e

theorem walk29 : Crest.Bound s.Z ε 2760
    ((letters s 0) * (letters s 11) * (letters s 18)⁻¹) 1 := by
  have e := Attempt.ticket3 (t:=2760) s.pos
    ((h36_23 s).ticket (r7_23 s))
    ((h36_13 s).flip.ticket (r23_13 s))
    ((h36_12 s).ticket (r11_12 s).reverse)
    (by decide)
  exact e

theorem walk30 : Crest.Bound s.Z ε 2400
    ((letters s 7) * (letters s 19)⁻¹ * (letters s 6)) 1 := by
  have e := Attempt.ticket3 (t:=2400) s.pos
    ((h45_02 s).flip.ticket (r27_02 s))
    ((h45_01 s).ticket (r3_01 s).reverse)
    ((h45_12 s).ticket (r17_12 s))
    (by decide)
  exact e

theorem small : Inputs (Crest.Bound s.Z ε) (letters s) (-1) := by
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
end MIPStar.Connes.Phase3Wing.FareTwine

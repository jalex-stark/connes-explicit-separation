import Connes.Phase3Gap.RushSaberLinks
import Connes.BlockBias.SaberVector

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.RushSaber
open RushSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

variable {G : Type} [Group G]

structure Inputs (R : ℕ → G → G → Prop) (X : Fin 20 → G) (j : G) : Prop where
  c0 : R 1077 ((X 10) * (X 3) * (X 10)⁻¹ * (X 0)⁻¹) 1
  c1 : R 803 ((X 10) * (X 4) * (X 10)⁻¹ * (X 3)⁻¹) 1
  c2 : R 647 ((X 10) * (X 0) * (X 10)⁻¹ * (X 13)⁻¹) 1
  c3 : R 690 ((X 9) * (X 16) * (X 9)⁻¹ * (X 16)⁻¹) 1
  c4 : R 4175 ((X 1) * (X 4) * (X 1)⁻¹ * (X 5)⁻¹) 1
  c5 : R 4415 ((X 8) * (X 3) * (X 8)⁻¹ * (X 0)) 1
  c6 : R 1388 ((X 4) * (X 13) * (X 4)⁻¹ * (X 13)⁻¹) 1
  c7 : R 835 ((X 16) * (X 16) * (X 16) * (X 0)⁻¹) 1
  c8 : R 976 ((X 0) * (X 0) * (X 0) * (X 17)⁻¹) 1
  c9 : R 2395 ((X 17) * (X 16) * (X 17) * (X 1)⁻¹) 1
  c10 : R 569 ((X 0) * (X 4) * (X 0)⁻¹ * (X 18)⁻¹) 1
  c11 : R 852 ((X 11)⁻¹ * (X 4) * (X 11) * (X 4)⁻¹) 1
  c12 : R 1122 ((X 9) * (X 3) * (X 9)⁻¹ * (X 3)⁻¹) 1
  c13 : R 768 ((X 9) * (X 4) * (X 9)⁻¹ * (X 4)⁻¹) 1
  c14 : R 608 ((X 10) * (X 11) * (X 10)⁻¹ * (X 12)⁻¹) 1
  c15 : R 4176 ((X 8) * (X 7) * (X 8)⁻¹ * (X 6)) 1
  c16 : R 700 ((X 6) * (X 0) * (X 6)⁻¹ * (X 0)⁻¹) 1
  c17 : R 7747 ((X 8) * (X 8) * (X 1)⁻¹) 1
  c18 : R 7856 ((X 2) * (X 6) * (X 2)⁻¹ * (X 19)⁻¹) 1
  c19 : R 7787 ((X 8) * (X 2) * (X 8)⁻¹ * (X 7)) 1
  c20 : R 612 ((X 6) * (X 7) * (X 6)⁻¹ * (X 7)⁻¹) 1
  c21 : R 8020 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c22 : R 564 ((X 6) * (X 4) * (X 6)⁻¹ * (X 4)⁻¹) 1
  c23 : R 1953 ((X 11)⁻¹ * (X 12)⁻¹ * (X 5)⁻¹ * (X 14)⁻¹) 1
  c24 : R 1014 ((X 14) * (X 11) * (X 12)) 1
  c25 : R 8398 ((X 2)⁻¹ * (X 5) * (X 2) * (X 13)⁻¹) 1
  c26 : R 1640 ((X 13)⁻¹ * (X 9) * (X 13) * (X 15)⁻¹) 1
  c27 : R 2662 ((X 15) * (X 9)⁻¹ * (X 15) * (X 9)⁻¹) j
  c28 : R 752 ((X 11)⁻¹ * (X 4) * (X 18)⁻¹) 1
  c29 : R 404 ((X 6) * (X 7) * (X 19)⁻¹) 1

def fee : Fin 20 → ℕ
  | 0 => 29
  | 1 => 332
  | 2 => 771
  | 3 => 100
  | 4 => 34
  | 5 => 332
  | 6 => 34
  | 7 => 29
  | 8 => 500
  | 9 => 29
  | 10 => 29
  | 11 => 70
  | 12 => 98
  | 13 => 100
  | 14 => 217
  | 15 => 238
  | 16 => 29
  | 17 => 148
  | 18 => 54
  | _ => 54

theorem mirror_all : ∀ i, Crest.Moves s.Z ε (fee i) (letters s i) (partners s i) := by
  intro i
  fin_cases i
  · exact ((h3_03 s).flip)
  · exact ((h5_01 s).flip)
  · exact ((h6_12 s))
  · exact ((h7_02 s).flip)
  · exact ((h8_12 s).flip)
  · exact ((h26_13 s).flip)
  · exact ((h9_13 s))
  · exact ((h10_02 s))
  · exact ((h11_03 s).flip)
  · exact ((h12_03 s))
  · exact ((h13_03 s))
  · exact ((h14_13 s).flip)
  · exact ((h21_02 s).flip)
  · exact ((h15_02 s))
  · exact ((h45_23 s))
  · exact ((h16_12 s).flip)
  · exact ((h17_02 s).flip)
  · exact ((h19_03 s).flip)
  · exact ((h32_23 s))
  · exact ((h40_13 s))

theorem blank {x : Fin 50} {i j : I} {z : J} (e : table.Edge x (table.Y z) i j false) :
    Attempt.Match s.Z ε 15 1 (s.ray x i j false) := by
  refine ⟨1,0,15*ε+0,Step.one _,AtVec.to_step (Quick.clear s e) (Step.one _),?_⟩
  push_cast
  linarith

theorem walk0 : Crest.Bound s.Z ε 1077
    ((letters s 10) * (letters s 3) * (letters s 10)⁻¹ * (letters s 0)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=1077) s.pos
    ((h22_23 s).ticket (r9_23 s))
    ((h22_13 s).flip.ticket (r23_13 s))
    ((h22_01 s).flip.ticket (r9_01 s).reverse)
    ((h22_02 s).ticket (r24_02 s).reverse)
    (by decide)
  exact e

theorem walk1 : Crest.Bound s.Z ε 803
    ((letters s 10) * (letters s 4) * (letters s 10)⁻¹ * (letters s 3)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=803) s.pos
    ((h23_12 s).flip.ticket (r11_12 s))
    ((h23_13 s).ticket (r22_13 s))
    ((h23_03 s).flip.ticket (r11_03 s).reverse)
    ((h23_02 s).ticket (r23_02 s).reverse)
    (by decide)
  exact e

theorem walk2 : Crest.Bound s.Z ε 647
    ((letters s 10) * (letters s 0) * (letters s 10)⁻¹ * (letters s 13)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=647) s.pos
    ((h24_03 s).ticket (r11_03 s))
    ((h24_13 s).flip.ticket (r24_13 s))
    ((h24_12 s).ticket (r11_12 s).reverse)
    ((h24_02 s).flip.ticket (r28_02 s).reverse)
    (by decide)
  exact e

theorem walk3 : Crest.Bound s.Z ε 690
    ((letters s 9) * (letters s 16) * (letters s 9)⁻¹ * (letters s 16)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=690) s.pos
    ((h25_23 s).ticket (r8_23 s))
    ((h25_13 s).flip.ticket (r19_13 s))
    ((h25_01 s).flip.ticket (r8_01 s).reverse)
    ((h25_02 s).ticket (r19_02 s).reverse)
    (by decide)
  exact e

theorem walk4 : Crest.Bound s.Z ε 4175
    ((letters s 1) * (letters s 4) * (letters s 1)⁻¹ * (letters s 5)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=4175) s.pos
    ((h26_23 s).flip.ticket (r6_23 s))
    ((h26_02 s).flip.ticket (r22_02 s))
    ((h26_01 s).ticket (r6_01 s).reverse)
    ((h26_13 s).ticket (r27_13 s).reverse)
    (by decide)
  exact e

theorem walk5 : Crest.Bound s.Z ε 4415
    ((letters s 8) * (letters s 3) * (letters s 8)⁻¹ * (letters s 0)) 1 := by
  have e := Attempt.ticket4 (t:=4415) s.pos
    ((h27_12 s).ticket (r17_12 s))
    ((h27_02 s).flip.ticket (r23_02 s))
    ((h27_03 s).ticket (r17_03 s).reverse)
    ((h27_13 s).flip.ticket (r24_13 s))
    (by decide)
  exact e

theorem walk6 : Crest.Bound s.Z ε 1388
    ((letters s 4) * (letters s 13) * (letters s 4)⁻¹ * (letters s 13)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=1388) s.pos
    ((h28_03 s).ticket (r13_03 s))
    ((h28_13 s).flip.ticket (r28_13 s))
    ((h28_12 s).ticket (r13_12 s).reverse)
    ((h28_02 s).flip.ticket (r28_02 s).reverse)
    (by decide)
  exact e

theorem walk7 : Crest.Bound s.Z ε 835
    ((letters s 16) * (letters s 16) * (letters s 16) * (letters s 0)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=835) s.pos
    ((h29_23 s).ticket (r3_23 s))
    ((h29_13 s).flip.ticket (r19_13 s))
    ((h29_01 s).flip.ticket (r3_01 s))
    ((h29_02 s).ticket (r24_02 s).reverse)
    (by decide)
  exact e

theorem walk8 : Crest.Bound s.Z ε 976
    ((letters s 0) * (letters s 0) * (letters s 0) * (letters s 17)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=976) s.pos
    ((h30_13 s).flip.ticket (r24_13 s))
    ((h30_12 s).ticket (r14_12 s))
    ((h30_02 s).flip.ticket (r24_02 s))
    ((h30_03 s).ticket (r18_03 s).reverse)
    (by decide)
  exact e

theorem walk9 : Crest.Bound s.Z ε 2395
    ((letters s 17) * (letters s 16) * (letters s 17) * (letters s 1)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=2395) s.pos
    ((h31_12 s).ticket (r18_12 s))
    ((h31_23 s).ticket (r3_23 s))
    ((h31_03 s).flip.ticket (r18_03 s))
    ((h31_01 s).ticket (r6_01 s).reverse)
    (by decide)
  exact e

theorem walk10 : Crest.Bound s.Z ε 569
    ((letters s 0) * (letters s 4) * (letters s 0)⁻¹ * (letters s 18)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=569) s.pos
    ((h32_02 s).flip.ticket (r24_02 s))
    ((h32_01 s).ticket (r7_01 s))
    ((h32_13 s).ticket (r24_13 s).reverse)
    ((h32_23 s).flip.ticket (r7_23 s).reverse)
    (by decide)
  exact e

theorem walk11 : Crest.Bound s.Z ε 852
    ((letters s 11)⁻¹ * (letters s 4) * (letters s 11) * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=852) s.pos
    ((h33_02 s).flip.ticket (r27_02 s).reverse)
    ((h33_03 s).ticket (r13_03 s))
    ((h33_13 s).flip.ticket (r20_13 s))
    ((h33_12 s).ticket (r13_12 s).reverse)
    (by decide)
  exact e

theorem walk12 : Crest.Bound s.Z ε 1122
    ((letters s 9) * (letters s 3) * (letters s 9)⁻¹ * (letters s 3)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=1122) s.pos
    ((h34_23 s).ticket (r8_23 s))
    ((h34_13 s).flip.ticket (r23_13 s))
    ((h34_01 s).flip.ticket (r8_01 s).reverse)
    ((h34_02 s).ticket (r23_02 s).reverse)
    (by decide)
  exact e

theorem walk13 : Crest.Bound s.Z ε 768
    ((letters s 9) * (letters s 4) * (letters s 9)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=768) s.pos
    ((h35_12 s).flip.ticket (r12_12 s))
    ((h35_13 s).ticket (r22_13 s))
    ((h35_03 s).flip.ticket (r12_03 s).reverse)
    ((h35_02 s).ticket (r22_02 s).reverse)
    (by decide)
  exact e

theorem walk14 : Crest.Bound s.Z ε 608
    ((letters s 10) * (letters s 11) * (letters s 10)⁻¹ * (letters s 12)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=608) s.pos
    ((h36_23 s).ticket (r9_23 s))
    ((h36_13 s).flip.ticket (r20_13 s))
    ((h36_01 s).flip.ticket (r9_01 s).reverse)
    ((h36_02 s).ticket (r20_02 s).reverse)
    (by decide)
  exact e

theorem walk15 : Crest.Bound s.Z ε 4176
    ((letters s 8) * (letters s 7) * (letters s 8)⁻¹ * (letters s 6)) 1 := by
  have e := Attempt.ticket4 (t:=4176) s.pos
    ((h37_03 s).flip.ticket (r17_03 s))
    ((h37_02 s).ticket (r25_02 s))
    ((h37_12 s).flip.ticket (r17_12 s).reverse)
    ((h37_13 s).ticket (r21_13 s))
    (by decide)
  exact e

theorem walk16 : Crest.Bound s.Z ε 700
    ((letters s 6) * (letters s 0) * (letters s 6)⁻¹ * (letters s 0)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=700) s.pos
    ((h38_13 s).ticket (r21_13 s))
    ((h38_03 s).flip.ticket (r14_03 s))
    ((h38_02 s).ticket (r21_02 s).reverse)
    ((h38_12 s).flip.ticket (r14_12 s).reverse)
    (by decide)
  exact e

theorem walk17 : Crest.Bound s.Z ε 7747
    ((letters s 8) * (letters s 8) * (letters s 1)⁻¹) 1 := by
  have e := Attempt.ticket3 (t:=7747) s.pos
    ((h39_03 s).flip.ticket (r17_03 s))
    ((h39_02 s).ticket (r26_02 s))
    ((h39_23 s).ticket (r6_23 s).reverse)
    (by decide)
  exact e

theorem walk18 : Crest.Bound s.Z ε 7856
    ((letters s 2) * (letters s 6) * (letters s 2)⁻¹ * (letters s 19)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=7856) s.pos
    ((h40_12 s).ticket (r15_12 s))
    ((h40_02 s).flip.ticket (r21_02 s))
    ((h40_03 s).ticket (r15_03 s).reverse)
    ((h40_13 s).flip.ticket (r25_13 s).reverse)
    (by decide)
  exact e

theorem walk19 : Crest.Bound s.Z ε 7787
    ((letters s 8) * (letters s 2) * (letters s 8)⁻¹ * (letters s 7)) 1 := by
  have e := Attempt.ticket4 (t:=7787) s.pos
    ((h41_13 s).flip.ticket (r26_13 s))
    ((h41_12 s).ticket (r15_12 s))
    ((h41_02 s).flip.ticket (r26_02 s).reverse)
    ((h41_03 s).ticket (r16_03 s))
    (by decide)
  exact e

theorem walk20 : Crest.Bound s.Z ε 612
    ((letters s 6) * (letters s 7) * (letters s 6)⁻¹ * (letters s 7)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=612) s.pos
    ((h42_01 s).flip.ticket (r5_01 s))
    ((h42_03 s).ticket (r16_03 s))
    ((h42_23 s).flip.ticket (r5_23 s).reverse)
    ((h42_12 s).flip.ticket (r16_12 s).reverse)
    (by decide)
  exact e

theorem walk21 : Crest.Bound s.Z ε 8020
    ((letters s 2) * (letters s 4) * (letters s 2)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=8020) s.pos
    ((h43_12 s).ticket (r15_12 s))
    ((h43_02 s).flip.ticket (r22_02 s))
    ((h43_03 s).ticket (r15_03 s).reverse)
    ((h43_13 s).flip.ticket (r22_13 s).reverse)
    (by decide)
  exact e

theorem walk22 : Crest.Bound s.Z ε 564
    ((letters s 6) * (letters s 4) * (letters s 6)⁻¹ * (letters s 4)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=564) s.pos
    ((h44_02 s).flip.ticket (r21_02 s))
    ((h44_03 s).ticket (r13_03 s))
    ((h44_13 s).flip.ticket (r21_13 s).reverse)
    ((h44_12 s).ticket (r13_12 s).reverse)
    (by decide)
  exact e

theorem walk23 : Crest.Bound s.Z ε 1953
    ((letters s 11)⁻¹ * (letters s 12)⁻¹ * (letters s 5)⁻¹ * (letters s 14)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=1953) s.pos
    ((h45_02 s).flip.ticket (r27_02 s).reverse)
    ((h45_01 s).ticket (r4_01 s).reverse)
    ((h45_13 s).ticket (r27_13 s).reverse)
    ((h45_23 s).flip.ticket (r4_23 s).reverse)
    (by decide)
  exact e

theorem walk24 : Crest.Bound s.Z ε 1014
    ((letters s 14) * (letters s 11) * (letters s 12)) 1 := by
  have e := Attempt.ticket4 (t:=1014) s.pos
    (blank s (z:=2) e46_02)
    ((h46_23 s).ticket (r4_23 s))
    ((h46_13 s).flip.ticket (r20_13 s))
    ((h46_01 s).flip.ticket (r4_01 s))
    (by decide)
  simpa only [one_mul,mul_one] using e

theorem walk25 : Crest.Bound s.Z ε 8398
    ((letters s 2)⁻¹ * (letters s 5) * (letters s 2) * (letters s 13)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=8398) s.pos
    ((h47_03 s).ticket (r15_03 s).reverse)
    ((h47_13 s).flip.ticket (r27_13 s))
    ((h47_12 s).ticket (r15_12 s))
    ((h47_02 s).flip.ticket (r28_02 s).reverse)
    (by decide)
  exact e

theorem walk26 : Crest.Bound s.Z ε 1640
    ((letters s 13)⁻¹ * (letters s 9) * (letters s 13) * (letters s 15)⁻¹) 1 := by
  have e := Attempt.ticket4 (t:=1640) s.pos
    ((h48_02 s).flip.ticket (r28_02 s).reverse)
    ((h48_03 s).ticket (r12_03 s))
    ((h48_13 s).flip.ticket (r28_13 s))
    ((h48_12 s).ticket (r10_12 s).reverse)
    (by decide)
  exact e

theorem walk27 : Crest.Bound s.Z ε 2662
    ((letters s 15) * (letters s 9)⁻¹ * (letters s 15) * (letters s 9)⁻¹) (-1) := by
  have e := Attempt.ticket4 (t:=2662) s.pos
    ((h49_03 s).ticket (r10_03 s))
    ((h49_23 s).flip.ticket (r8_23 s).reverse)
    ((h49_12 s).flip.ticket (r10_12 s))
    ((h49_01 s).flip.ticket (r8_01 s).reverse)
    (by decide)
  exact e

theorem walk28 : Crest.Bound s.Z ε 752
    ((letters s 11)⁻¹ * (letters s 4) * (letters s 18)⁻¹) 1 := by
  have e := Attempt.ticket3 (t:=752) s.pos
    ((h33_02 s).flip.ticket (r27_02 s).reverse)
    ((h33_03 s).ticket (r13_03 s))
    ((h33_23 s).flip.ticket (r7_23 s).reverse)
    (by decide)
  exact e

theorem walk29 : Crest.Bound s.Z ε 404
    ((letters s 6) * (letters s 7) * (letters s 19)⁻¹) 1 := by
  have e := Attempt.ticket3 (t:=404) s.pos
    ((h42_01 s).flip.ticket (r5_01 s))
    ((h42_03 s).ticket (r16_03 s))
    ((h42_13 s).flip.ticket (r25_13 s).reverse)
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

#print axioms mirror_all
#print axioms small

end
end MIPStar.Connes.Phase3Gap.RushSaber

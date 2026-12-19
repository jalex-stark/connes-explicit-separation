import Connes.Phase3Gap.FastFoldLinks
import Connes.CrownLetters

/-! Reprice the existing Fold65 axes with their individual costs. -/
namespace MIPStar.Connes.Phase3Gap.FastFold
open Square Win Crown Fold65
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem cycle0 : AtVec s.Z ((471:ℕ)*ε)
    (read (letters s) (words 0)) (target (-1) 0) := by
  rw [word0,sign0]
  have qe := Attempt.ticket4 (t:=471) s.pos
    ((h24_23 s).ticket (r11_23 s))
    ((h24_13 s).flip.ticket (r37_13 s))
    ((h24_01 s).flip.ticket (r11_01 s).reverse)
    ((h24_02 s).ticket (r37_02 s).reverse)
    (by decide)
  exact qe

theorem cycle1 : AtVec s.Z ((554:ℕ)*ε)
    (read (letters s) (words 1)) (target (-1) 1) := by
  rw [word1,sign1]
  have qe := Attempt.ticket4 (t:=554) s.pos
    ((h25_23 s).ticket (r11_23 s))
    ((h25_13 s).flip.ticket (r43_13 s))
    ((h25_01 s).flip.ticket (r11_01 s).reverse)
    ((h25_02 s).ticket (r36_02 s).reverse)
    (by decide)
  exact qe

theorem cycle2 : AtVec s.Z ((699:ℕ)*ε)
    (read (letters s) (words 2)) (target (-1) 2) := by
  rw [word2,sign2]
  have qe := Attempt.ticket4 (t:=699) s.pos
    ((h26_02 s).ticket (r40_02 s))
    ((h26_12 s).flip.ticket (r26_12 s))
    ((h26_13 s).ticket (r40_13 s))
    ((h26_03 s).flip.ticket (r31_03 s).reverse)
    (by decide)
  exact qe

theorem cycle3 : AtVec s.Z ((602:ℕ)*ε)
    (read (letters s) (words 3)) (target (-1) 3) := by
  rw [word3,sign3]
  have qe := Attempt.ticket4 (t:=602) s.pos
    ((h27_03 s).ticket (r31_03 s))
    ((h27_23 s).flip.ticket (r10_23 s))
    ((h27_12 s).flip.ticket (r31_12 s).reverse)
    ((h27_01 s).flip.ticket (r10_01 s).reverse)
    (by decide)
  exact qe

theorem cycle4 : AtVec s.Z ((796:ℕ)*ε)
    (read (letters s) (words 4)) (target (-1) 4) := by
  rw [word4,sign4]
  have qe := Attempt.ticket4 (t:=796) s.pos
    ((h28_12 s).ticket (r31_12 s))
    ((h28_23 s).ticket (r9_23 s))
    ((h28_03 s).flip.ticket (r31_03 s).reverse)
    ((h28_01 s).ticket (r9_01 s).reverse)
    (by decide)
  exact qe

theorem cycle5 : AtVec s.Z ((529:ℕ)*ε)
    (read (letters s) (words 5)) (target (-1) 5) := by
  rw [word5,sign5]
  have qe := Attempt.ticket4 (t:=529) s.pos
    ((h29_02 s).ticket (r39_02 s))
    ((h29_12 s).flip.ticket (r24_12 s))
    ((h29_13 s).ticket (r39_13 s).reverse)
    ((h29_03 s).flip.ticket (r18_03 s).reverse)
    (by decide)
  exact qe

theorem cycle6 : AtVec s.Z ((772:ℕ)*ε)
    (read (letters s) (words 6)) (target (-1) 6) := by
  rw [word6,sign6]
  have qe := Attempt.ticket4 (t:=772) s.pos
    ((h30_23 s).flip.ticket (r9_23 s).reverse)
    ((h30_12 s).flip.ticket (r24_12 s))
    ((h30_01 s).flip.ticket (r9_01 s))
    ((h30_03 s).ticket (r29_03 s).reverse)
    (by decide)
  exact qe

theorem cycle7 : AtVec s.Z ((685:ℕ)*ε)
    (read (letters s) (words 7)) (target (-1) 7) := by
  rw [word7,sign7]
  have qe := Attempt.ticket4 (t:=685) s.pos
    ((h31_23 s).flip.ticket (r13_23 s))
    ((h31_02 s).flip.ticket (r38_02 s))
    ((h31_01 s).ticket (r9_01 s).reverse)
    ((h31_13 s).ticket (r33_13 s).reverse)
    (by decide)
  exact qe

theorem cycle8 : AtVec s.Z ((505:ℕ)*ε)
    (read (letters s) (words 8)) (target (-1) 8) := by
  rw [word8,sign8]
  have qe := Attempt.ticket4 (t:=505) s.pos
    ((h32_12 s).flip.ticket (r28_12 s).reverse)
    ((h32_01 s).flip.ticket (r8_01 s))
    ((h32_03 s).ticket (r28_03 s))
    ((h32_23 s).flip.ticket (r6_23 s).reverse)
    (by decide)
  exact qe

theorem cycle9 : AtVec s.Z ((806:ℕ)*ε)
    (read (letters s) (words 9)) (target (-1) 9) := by
  rw [word9,sign9]
  have qe := Attempt.ticket4 (t:=806) s.pos
    ((h33_03 s).ticket (r27_03 s))
    ((h33_13 s).flip.ticket (r37_13 s))
    ((h33_12 s).ticket (r27_12 s))
    ((h33_02 s).flip.ticket (r44_02 s).reverse)
    (by decide)
  exact qe

theorem cycle10 : AtVec s.Z ((616:ℕ)*ε)
    (read (letters s) (words 10)) (target (-1) 10) := by
  rw [word10,sign10]
  have qe := Attempt.ticket3 (t:=616) s.pos
    ((h34_02 s).ticket (r44_02 s))
    ((h34_23 s).ticket (r15_23 s))
    ((h34_03 s).flip.ticket (r32_03 s).reverse)
    (by decide)
  exact qe

theorem cycle11 : AtVec s.Z ((826:ℕ)*ε)
    (read (letters s) (words 11)) (target (-1) 11) := by
  rw [word11,sign11]
  have qe := Attempt.ticket4 (t:=826) s.pos
    ((h35_02 s).flip.ticket (r34_02 s))
    ((h35_01 s).ticket (r16_01 s))
    ((h35_13 s).ticket (r34_13 s))
    ((h35_23 s).flip.ticket (r10_23 s))
    (by decide)
  exact qe

theorem cycle12 : AtVec s.Z ((651:ℕ)*ε)
    (read (letters s) (words 12)) (target (-1) 12) := by
  rw [word12,sign12]
  have qe := Attempt.ticket3 (t:=651) s.pos
    ((h36_12 s).ticket (r28_12 s))
    ((h36_23 s).ticket (r9_23 s))
    ((h36_13 s).flip.ticket (r39_13 s))
    (by decide)
  exact qe

theorem cycle13 : AtVec s.Z ((962:ℕ)*ε)
    (read (letters s) (words 13)) (target (-1) 13) := by
  rw [word13,sign13]
  have qe := Attempt.ticket4 (t:=962) s.pos
    ((h37_01 s).flip.ticket (r9_01 s))
    ((h37_03 s).ticket (r27_03 s))
    ((h37_23 s).flip.ticket (r9_23 s).reverse)
    ((h37_12 s).flip.ticket (r27_12 s).reverse)
    (by decide)
  exact qe

theorem cycle14 : AtVec s.Z ((748:ℕ)*ε)
    (read (letters s) (words 14)) (target (-1) 14) := by
  rw [word14,sign14]
  have qe := Attempt.ticket4 (t:=748) s.pos
    ((h38_23 s).ticket (r9_23 s))
    ((h38_03 s).flip.ticket (r25_03 s))
    ((h38_01 s).ticket (r9_01 s).reverse)
    ((h38_12 s).ticket (r25_12 s).reverse)
    (by decide)
  exact qe

theorem cycle15 : AtVec s.Z ((602:ℕ)*ε)
    (read (letters s) (words 15)) (target (-1) 15) := by
  rw [word15,sign15]
  have qe := Attempt.ticket4 (t:=602) s.pos
    ((h39_02 s).flip.ticket (r36_02 s))
    ((h39_01 s).ticket (r12_01 s))
    ((h39_13 s).ticket (r36_13 s).reverse)
    ((h39_23 s).flip.ticket (r12_23 s).reverse)
    (by decide)
  exact qe

theorem cycle16 : AtVec s.Z ((224:ℕ)*ε)
    (read (letters s) (words 16)) (target (-1) 16) := by
  rw [word16,sign16]
  have qe := Attempt.ticket3 (t:=224) s.pos
    ((h40_02 s).flip.ticket (r37_02 s))
    ((h40_01 s).ticket (r10_01 s))
    ((h40_12 s).ticket (r20_12 s).reverse)
    (by decide)
  exact qe

theorem cycle17 : AtVec s.Z ((545:ℕ)*ε)
    (read (letters s) (words 17)) (target (-1) 17) := by
  rw [word17,sign17]
  have qe := Attempt.ticket4 (t:=545) s.pos
    ((h41_03 s).ticket (r27_03 s))
    ((h41_13 s).flip.ticket (r43_13 s))
    ((h41_12 s).ticket (r20_12 s).reverse)
    ((h41_02 s).flip.ticket (r43_02 s).reverse)
    (by decide)
  exact qe

theorem cycle18 : AtVec s.Z ((806:ℕ)*ε)
    (read (letters s) (words 18)) (target (-1) 18) := by
  rw [word18,sign18]
  have qe := Attempt.ticket4 (t:=806) s.pos
    ((h42_01 s).ticket (r14_01 s))
    ((h42_12 s).ticket (r27_12 s))
    ((h42_23 s).ticket (r14_23 s).reverse)
    ((h42_03 s).flip.ticket (r27_03 s).reverse)
    (by decide)
  exact qe

theorem cycle19 : AtVec s.Z ((592:ℕ)*ε)
    (read (letters s) (words 19)) (target (-1) 19) := by
  rw [word19,sign19]
  have qe := Attempt.ticket4 (t:=592) s.pos
    ((h43_23 s).flip.ticket (r14_23 s))
    ((h43_12 s).flip.ticket (r25_12 s))
    ((h43_01 s).flip.ticket (r14_01 s).reverse)
    ((h43_03 s).ticket (r25_03 s).reverse)
    (by decide)
  exact qe

theorem cycle20 : AtVec s.Z ((378:ℕ)*ε)
    (read (letters s) (words 20)) (target (-1) 20) := by
  rw [word20,sign20]
  have qe := Attempt.ticket3 (t:=378) s.pos
    ((h44_23 s).flip.ticket (r4_23 s))
    ((h44_02 s).flip.ticket (r38_02 s))
    ((h44_03 s).ticket (r30_03 s).reverse)
    (by decide)
  exact qe

theorem cycle21 : AtVec s.Z ((765:ℕ)*ε)
    (read (letters s) (words 21)) (target (-1) 21) := by
  rw [word21,sign21]
  have qe := Attempt.ticket4 (t:=765) s.pos
    ((h45_23 s).ticket (r8_23 s))
    ((h45_03 s).flip.ticket (r19_03 s))
    ((h45_01 s).ticket (r4_01 s).reverse)
    ((h45_12 s).ticket (r23_12 s).reverse)
    (by decide)
  exact qe

theorem cycle22 : AtVec s.Z ((573:ℕ)*ε)
    (read (letters s) (words 22)) (target (-1) 22) := by
  rw [word22,sign22]
  have qe := Attempt.ticket3 (t:=573) s.pos
    ((h46_23 s).ticket (r6_23 s))
    ((h46_03 s).flip.ticket (r19_03 s))
    ((h46_02 s).ticket (r33_02 s).reverse)
    (by decide)
  exact qe

theorem cycle23 : AtVec s.Z ((707:ℕ)*ε)
    (read (letters s) (words 23)) (target (-1) 23) := by
  rw [word23,sign23]
  have qe := Attempt.ticket4 (t:=707) s.pos
    ((h47_13 s).flip.ticket (r33_13 s))
    ((h47_01 s).flip.ticket (r6_01 s))
    ((h47_02 s).ticket (r33_02 s).reverse)
    ((h47_23 s).ticket (r17_23 s).reverse)
    (by decide)
  exact qe

theorem cycle24 : AtVec s.Z ((417:ℕ)*ε)
    (read (letters s) (words 24)) (target (-1) 24) := by
  rw [word24,sign24]
  have qe := Attempt.ticket3 (t:=417) s.pos
    ((h48_03 s).ticket (r23_03 s))
    ((h48_13 s).flip.ticket (r41_13 s))
    ((h48_01 s).flip.ticket (r17_01 s).reverse)
    (by decide)
  exact qe

theorem cycle25 : AtVec s.Z ((870:ℕ)*ε)
    (read (letters s) (words 25)) (target (-1) 25) := by
  rw [word25,sign25]
  have qe := Attempt.ticket4 (t:=870) s.pos
    ((h49_23 s).flip.ticket (r17_23 s))
    ((h49_12 s).flip.ticket (r23_12 s))
    ((h49_01 s).flip.ticket (r17_01 s).reverse)
    ((h49_03 s).ticket (r19_03 s).reverse)
    (by decide)
  exact qe

theorem cycle26 : AtVec s.Z ((592:ℕ)*ε)
    (read (letters s) (words 26)) (target (-1) 26) := by
  rw [word26,sign26]
  have qe := Attempt.ticket4 (t:=592) s.pos
    ((h50_02 s).flip.ticket (r38_02 s))
    ((h50_03 s).ticket (r23_03 s))
    ((h50_13 s).flip.ticket (r38_13 s).reverse)
    ((h50_12 s).ticket (r23_12 s).reverse)
    (by decide)
  exact qe

theorem cycle27 : AtVec s.Z ((660:ℕ)*ε)
    (read (letters s) (words 27)) (target (-1) 27) := by
  rw [word27,sign27]
  have qe := Attempt.ticket4 (t:=660) s.pos
    ((h51_02 s).ticket (r41_02 s))
    ((h51_12 s).flip.ticket (r23_12 s))
    ((h51_13 s).ticket (r33_13 s).reverse)
    ((h51_03 s).flip.ticket (r23_03 s).reverse)
    (by decide)
  exact qe

theorem cycle28 : AtVec s.Z ((768:ℕ)*ε)
    (read (letters s) (words 28)) (target (-1) 28) := by
  rw [word28,sign28]
  have qe := Attempt.ticket4 (t:=768) s.pos
    ((h52_01 s).flip.ticket (r8_01 s))
    ((h52_03 s).ticket (r27_03 s))
    ((h52_23 s).flip.ticket (r8_23 s).reverse)
    ((h52_12 s).flip.ticket (r27_12 s).reverse)
    (by decide)
  exact qe

theorem cycle29 : AtVec s.Z ((554:ℕ)*ε)
    (read (letters s) (words 29)) (target (-1) 29) := by
  rw [word29,sign29]
  have qe := Attempt.ticket4 (t:=554) s.pos
    ((h53_23 s).ticket (r8_23 s))
    ((h53_03 s).flip.ticket (r25_03 s))
    ((h53_01 s).ticket (r8_01 s).reverse)
    ((h53_12 s).ticket (r25_12 s).reverse)
    (by decide)
  exact qe

theorem cycle30 : AtVec s.Z ((554:ℕ)*ε)
    (read (letters s) (words 30)) (target (-1) 30) := by
  rw [word30,sign30]
  have qe := Attempt.ticket4 (t:=554) s.pos
    ((h54_23 s).ticket (r8_23 s))
    ((h54_03 s).flip.ticket (r24_03 s))
    ((h54_01 s).ticket (r8_01 s).reverse)
    ((h54_12 s).ticket (r24_12 s).reverse)
    (by decide)
  exact qe

theorem cycle31 : AtVec s.Z ((592:ℕ)*ε)
    (read (letters s) (words 31)) (target (-1) 31) := by
  rw [word31,sign31]
  have qe := Attempt.ticket4 (t:=592) s.pos
    ((h55_13 s).ticket (r38_13 s))
    ((h55_03 s).flip.ticket (r29_03 s))
    ((h55_02 s).ticket (r38_02 s).reverse)
    ((h55_12 s).flip.ticket (r29_12 s).reverse)
    (by decide)
  exact qe

theorem cycle32 : AtVec s.Z ((506:ℕ)*ε)
    (read (letters s) (words 32)) (target (-1) 32) := by
  rw [word32,sign32]
  have qe := Attempt.ticket4 (t:=506) s.pos
    ((h56_02 s).flip.ticket (r38_02 s))
    ((h56_03 s).ticket (r18_03 s))
    ((h56_13 s).flip.ticket (r38_13 s).reverse)
    ((h56_12 s).ticket (r21_12 s).reverse)
    (by decide)
  exact qe

theorem cycle33 : AtVec s.Z ((633:ℕ)*ε)
    (read (letters s) (words 33)) (target (-1) 33) := by
  rw [word33,sign33]
  have qe := Attempt.ticket4 (t:=633) s.pos
    ((h57_02 s).flip.ticket (r40_02 s).reverse)
    ((h57_01 s).ticket (r14_01 s))
    ((h57_13 s).ticket (r40_13 s))
    ((h57_23 s).flip.ticket (r3_23 s).reverse)
    (by decide)
  exact qe

theorem cycle34 : AtVec s.Z ((513:ℕ)*ε)
    (read (letters s) (words 34)) (target (-1) 34) := by
  rw [word34,sign34]
  have qe := Attempt.ticket3 (t:=513) s.pos
    ((h58_23 s).ticket (r12_23 s))
    ((h58_13 s).flip.ticket (r43_13 s))
    ((h58_12 s).ticket (r18_12 s).reverse)
    (by decide)
  exact qe

theorem cycle35 : AtVec s.Z ((478:ℕ)*ε)
    (read (letters s) (words 35)) (target (-1) 35) := by
  rw [word35,sign35]
  have qe := Attempt.ticket4 (t:=478) s.pos
    ((h59_03 s).flip.ticket (r25_03 s))
    ((h59_01 s).ticket (r12_01 s))
    ((h59_12 s).ticket (r18_12 s).reverse)
    ((h59_23 s).ticket (r7_23 s).reverse)
    (by decide)
  exact qe

theorem cycle36 : AtVec s.Z ((447:ℕ)*ε)
    (read (letters s) (words 36)) (target (-1) 36) := by
  rw [word36,sign36]
  have qe := Attempt.ticket3 (t:=447) s.pos
    ((h60_12 s).ticket (r32_12 s))
    ((h60_23 s).ticket (r3_23 s))
    ((h60_13 s).flip.ticket (r44_13 s).reverse)
    (by decide)
  exact qe

theorem cycle37 : AtVec s.Z ((752:ℕ)*ε)
    (read (letters s) (words 37)) (target (-1) 37) := by
  rw [word37,sign37]
  have qe := Attempt.ticket4 (t:=752) s.pos
    ((h61_23 s).ticket (r3_23 s))
    ((h61_03 s).flip.ticket (r21_03 s))
    ((h61_01 s).ticket (r3_01 s).reverse)
    ((h61_12 s).ticket (r21_12 s).reverse)
    (by decide)
  exact qe

theorem cycle38 : AtVec s.Z ((602:ℕ)*ε)
    (read (letters s) (words 38)) (target (-1) 38) := by
  rw [word38,sign38]
  have qe := Attempt.ticket4 (t:=602) s.pos
    ((h62_02 s).flip.ticket (r38_02 s))
    ((h62_03 s).ticket (r31_03 s))
    ((h62_13 s).flip.ticket (r38_13 s).reverse)
    ((h62_12 s).ticket (r22_12 s).reverse)
    (by decide)
  exact qe

theorem cycle39 : AtVec s.Z ((446:ℕ)*ε)
    (read (letters s) (words 39)) (target (-1) 39) := by
  rw [word39,sign39]
  have qe := Attempt.ticket4 (t:=446) s.pos
    ((h63_23 s).ticket (r12_23 s))
    ((h63_13 s).flip.ticket (r35_13 s))
    ((h63_01 s).flip.ticket (r12_01 s).reverse)
    ((h63_02 s).ticket (r35_02 s).reverse)
    (by decide)
  exact qe

theorem cycle40 : AtVec s.Z ((660:ℕ)*ε)
    (read (letters s) (words 40)) (target (-1) 40) := by
  rw [word40,sign40]
  have qe := Attempt.ticket4 (t:=660) s.pos
    ((h64_23 s).ticket (r5_23 s))
    ((h64_03 s).flip.ticket (r22_03 s))
    ((h64_01 s).ticket (r5_01 s).reverse)
    ((h64_12 s).ticket (r22_12 s).reverse)
    (by decide)
  exact qe

def flag : Fin 41 → ℕ
  | 0 => 471
  | 1 => 554
  | 2 => 699
  | 3 => 602
  | 4 => 796
  | 5 => 529
  | 6 => 772
  | 7 => 685
  | 8 => 505
  | 9 => 806
  | 10 => 616
  | 11 => 826
  | 12 => 651
  | 13 => 962
  | 14 => 748
  | 15 => 602
  | 16 => 224
  | 17 => 545
  | 18 => 806
  | 19 => 592
  | 20 => 378
  | 21 => 765
  | 22 => 573
  | 23 => 707
  | 24 => 417
  | 25 => 870
  | 26 => 592
  | 27 => 660
  | 28 => 768
  | 29 => 554
  | 30 => 554
  | 31 => 592
  | 32 => 506
  | 33 => 633
  | 34 => 513
  | 35 => 478
  | 36 => 447
  | 37 => 752
  | 38 => 602
  | 39 => 446
  | _ => 660

theorem cycles (i : Fin 41) :
    Crest.Bound s.Z ε (flag i) (read (letters s) (words i)) (target (-1) i) := by
  fin_cases i
  · exact cycle0 s
  · exact cycle1 s
  · exact cycle2 s
  · exact cycle3 s
  · exact cycle4 s
  · exact cycle5 s
  · exact cycle6 s
  · exact cycle7 s
  · exact cycle8 s
  · exact cycle9 s
  · exact cycle10 s
  · exact cycle11 s
  · exact cycle12 s
  · exact cycle13 s
  · exact cycle14 s
  · exact cycle15 s
  · exact cycle16 s
  · exact cycle17 s
  · exact cycle18 s
  · exact cycle19 s
  · exact cycle20 s
  · exact cycle21 s
  · exact cycle22 s
  · exact cycle23 s
  · exact cycle24 s
  · exact cycle25 s
  · exact cycle26 s
  · exact cycle27 s
  · exact cycle28 s
  · exact cycle29 s
  · exact cycle30 s
  · exact cycle31 s
  · exact cycle32 s
  · exact cycle33 s
  · exact cycle34 s
  · exact cycle35 s
  · exact cycle36 s
  · exact cycle37 s
  · exact cycle38 s
  · exact cycle39 s
  · exact cycle40 s

#print axioms cycles

end
end MIPStar.Connes.Phase3Gap.FastFold

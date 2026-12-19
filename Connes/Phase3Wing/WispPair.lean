import Connes.Phase3Wing.WispFlags
import Connes.Phase3Gap.PricesL2

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Wing.WispFlags
open Phase3Gap
open Square Crest Arch Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {G : Type} [Group G]

structure Half (R : ℕ → G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c0 : R 122973 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 29881 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c2 : R 0 ((X 3) * (X 10) * (X 3)⁻¹ * (X 10)⁻¹) 1
  c3 : R 87850 ((X 10) * (X 17) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c4 : R 2788 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c5 : R 3619 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c6 : R 430585 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c7 : R 0 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c8 : R 93313 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c9 : R 3399 ((X 1) * (X 1) * (X 1)) 1
  c10 : R 20640 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c11 : R 17062 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c12 : R 0 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c13 : R 591922 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c14 : R 512028 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c15 : R 0 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R 6961 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R 0 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R 54634 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c19 : R 2597 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c20 : R 101951 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c21 : R 5770 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c22 : R 2984 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c23 : R 13554 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c24 : R 0 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c25 : R 273970 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c26 : R 0 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c27 : R 28549 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c28 : R 0 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c29 : R 438581 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c30 : R 0 ((X 2) * (X 10) * (X 2)⁻¹ * (X 14)⁻¹) 1
  c31 : R 0 ((X 6) * (X 14) * (X 6)⁻¹ * (X 16)⁻¹) 1
  c32 : R 23363 ((X 16) * (X 14) * (X 16)⁻¹ * (X 14)⁻¹) j
  c33 : R 0 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R 5188 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R 710 ((X 7) * (X 8) * (X 21)⁻¹) 1
  c36 : R 0 ((X 3) * (X 3) * (X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 10)⁻¹) 1
  c37 : R 49594 ((X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c38 : R 137283 ((X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c39 : R 414523 ((X 3) * (X 3) * (X 10)⁻¹ * (X 11) * (X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1

theorem pair {X : Fin 48 → U d} (p : 0 ≤ η) (h : Large (Bound Z η) X (-1)) :
    Half (Bound (state Z) η) (reflect X) (-1) := by
  constructor
  · change Bound (state Z) η 122973 (Arch.move X 0 3 * Arch.move X 0 0 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=89583) (b:=84245) p (by decide) h.c0 h.c1
  · change Bound (state Z) η 29881 (Arch.move X 0 3 * Arch.move X 0 4 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=22326) (b:=19860) p (by decide) h.c2 h.c3
  · change Bound (state Z) η 0 (Arch.move X 0 3 * Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 1
      10)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c4 h.c5
  · change Bound (state Z) η 87850 (Arch.move X 1 10 * Arch.move X 0 17 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0
      17)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=62090) (b:=62148) p (by decide) h.c6 h.c7
  · change Bound (state Z) η 2788 (Arch.move X 0 1 * Arch.move X 0 5 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 6)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=1971) (b:=1971) p (by decide) h.c8 h.c9
  · change Bound (state Z) η 3619 (Arch.move X 0 1 * Arch.move X 0 2 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 7)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=2559) (b:=2559) p (by decide) h.c10 h.c11
  · change Bound (state Z) η 430585 (Arch.move X 0 17 * Arch.move X 0 17 * Arch.move X 0 17 * (Arch.move X 0 0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=304469) (b:=304469) p (by decide) h.c12 h.c13
  · change Bound (state Z) η 0 (Arch.move X 0 0 * Arch.move X 0 0 * Arch.move X 0 0 * (Arch.move X 0 18)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c14 h.c15
  · change Bound (state Z) η 93313 (Arch.move X 0 18 * Arch.move X 0 18 * Arch.move X 0 17 * (Arch.move X 0 1)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=65982) (b:=65982) p (by decide) h.c16 h.c17
  · change Bound (state Z) η 3399 (Arch.move X 0 1 * Arch.move X 0 1 * Arch.move X 0 1) 1
    simp only [Arch.move,pulse_mul]
    exact twoOne (a:=2403) (b:=2403) p (by decide) h.c18 h.c19
  · change Bound (state Z) η 20640 (Arch.move X 0 1 * Arch.move X 0 4 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=14594) (b:=14594) p (by decide) h.c20 h.c21
  · change Bound (state Z) η 17062 (Arch.move X 0 5 * Arch.move X 0 6 * (Arch.move X 0 5)⁻¹ * (Arch.move X 0 6)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=12064) (b:=12064) p (by decide) h.c22 h.c23
  · change Bound (state Z) η 0 (Arch.move X 0 4 * Arch.move X 0 0 * (Arch.move X 0 4)⁻¹ * (Arch.move X 0 19)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c24 h.c25
  · change Bound (state Z) η 591922 ((Arch.move X 0 11)⁻¹ * Arch.move X 0 0 * Arch.move X 0 11 * (Arch.move X 0
      0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=418552) (b:=418552) p (by decide) h.c26 h.c27
  · change Bound (state Z) η 512028 (Arch.move X 0 11 * Arch.move X 0 4 * (Arch.move X 0 11)⁻¹ * (Arch.move X 0
      4)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=362058) (b:=362058) p (by decide) h.c28 h.c29
  · change Bound (state Z) η 0 (Arch.move X 0 7 * Arch.move X 0 2 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 20)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c30 h.c31
  · change Bound (state Z) η 6961 ((Arch.move X 0 8)⁻¹ * Arch.move X 0 2 * Arch.move X 0 8 * (Arch.move X 0 2)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=4922) (b:=4922) p (by decide) h.c32 h.c33
  · change Bound (state Z) η 0 (Arch.move X 0 1 * Arch.move X 0 8 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 9)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c34 h.c35
  · change Bound (state Z) η 54634 (Arch.move X 0 9 * Arch.move X 0 8 * (Arch.move X 0 9)⁻¹ * (Arch.move X 0 21)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=38632) (b:=38632) p (by decide) h.c36 h.c37
  · change Bound (state Z) η 2597 (Arch.move X 0 7 * Arch.move X 0 8 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 8)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=1836) (b:=1836) p (by decide) h.c38 h.c39
  · change Bound (state Z) η 101951 (Arch.move X 0 2 * Arch.move X 0 0 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 0)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=72090) (b:=72090) p (by decide) h.c40 h.c41
  · change Bound (state Z) η 5770 (Arch.move X 0 2 * Arch.move X 0 4 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=4080) (b:=4080) p (by decide) h.c42 h.c43
  · change Bound (state Z) η 2984 (Arch.move X 0 2 * Arch.move X 0 5 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=2110) (b:=2110) p (by decide) h.c44 h.c45
  · change Bound (state Z) η 13554 (Arch.move X 0 7 * Arch.move X 0 5 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=9584) (b:=9584) p (by decide) h.c46 h.c47
  · change Bound (state Z) η 0 (Arch.move X 0 2 * Arch.move X 0 6 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 15)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c48 h.c49
  · change Bound (state Z) η 273970 ((Arch.move X 0 3)⁻¹ * Arch.move X 0 11 * Arch.move X 0 3 * (Arch.move X 0
      12)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=205782) (b:=180868) p (by decide) h.c50 h.c51
  · change Bound (state Z) η 0 (Arch.move X 0 6 * Arch.move X 0 4 * (Arch.move X 0 23)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c52 h.c53
  · change Bound (state Z) η 28549 (Arch.move X 0 4 * Arch.move X 0 6 * (Arch.move X 0 23)⁻¹ * (Arch.move X 0
      13)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=20187) (b:=20187) p (by decide) h.c54 h.c55
  · change Bound (state Z) η 0 (Arch.move X 0 13 * Arch.move X 0 12 * (Arch.move X 0 22)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c56 h.c57
  · change Bound (state Z) η 438581 (Arch.move X 0 12 * Arch.move X 0 13 * (Arch.move X 0 22)⁻¹ * (Arch.move X 0
      15)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=310123) (b:=310123) p (by decide) h.c58 h.c59
  · change Bound (state Z) η 0 (Arch.move X 0 2 * Arch.move X 1 10 * (Arch.move X 0 2)⁻¹ * (Arch.move X 1
      14)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c60 h.c61
  · change Bound (state Z) η 0 (Arch.move X 0 6 * Arch.move X 1 14 * (Arch.move X 0 6)⁻¹ * (Arch.move X 1
      16)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c62 h.c63
  · change Bound (state Z) η 23363 (Arch.move X 1 16 * Arch.move X 1 14 * (Arch.move X 1 16)⁻¹ * (Arch.move X 1
      14)⁻¹) (-1)
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoNeg (a:=15766) (b:=17240) p (by decide) h.c64 h.c65
  · change Bound (state Z) η 0 ((Arch.move X 0 11)⁻¹ * Arch.move X 0 0 * (Arch.move X 0 19)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c66 h.c67
  · change Bound (state Z) η 5188 ((Arch.move X 0 8)⁻¹ * Arch.move X 0 2 * (Arch.move X 0 20)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=3668) (b:=3668) p (by decide) h.c68 h.c69
  · change Bound (state Z) η 710 (Arch.move X 0 7 * Arch.move X 0 8 * (Arch.move X 0 21)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=502) (b:=502) p (by decide) h.c70 h.c71
  · change Bound (state Z) η 0 (Arch.move X 0 3 * Arch.move X 0 3 * Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ *
      (Arch.move X 0 3)⁻¹ * (Arch.move X 1 10)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c72 h.c73
  · change Bound (state Z) η 49594 (Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * Arch.move X 0 0
      * Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0 4)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=39177) (b:=30409) p (by decide) h.c74 h.c75
  · change Bound (state Z) η 137283 (Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * Arch.move X 0 4
      * Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0 5)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=102888) (b:=90888) p (by decide) h.c76 h.c77
  · change Bound (state Z) η 414523 (Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * Arch.move X 0 11 *
      Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 12)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=309324) (b:=275948) p (by decide) h.c78 h.c79

#print axioms pair
end
end MIPStar.Connes.Phase3Wing.WispFlags

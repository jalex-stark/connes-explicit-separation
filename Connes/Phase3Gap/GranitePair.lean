import Connes.Phase3Gap.GraniteFlags
import Connes.Phase3Gap.PricesL2

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Gap.GraniteFlags
open Square Crest Arch Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {G : Type} [Group G]

structure Half (R : ℕ → G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c0 : R 9878 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 45104 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c2 : R 0 ((X 3) * (X 10) * (X 3)⁻¹ * (X 10)⁻¹) 1
  c3 : R 73541 ((X 10) * (X 17) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c4 : R 341 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c5 : R 422 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c6 : R 152495 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c7 : R 0 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c8 : R 34349 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c9 : R 426 ((X 1) * (X 1) * (X 1)) 1
  c10 : R 8811 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c11 : R 297 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c12 : R 0 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c13 : R 42220 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c14 : R 161685 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c15 : R 0 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R 8856 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R 0 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R 30557 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c19 : R 329 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c20 : R 269 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c21 : R 34462 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c22 : R 281 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c23 : R 341 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c24 : R 0 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c25 : R 34658 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c26 : R 0 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c27 : R 75153 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c28 : R 0 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c29 : R 9879 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c30 : R 0 ((X 2) * (X 10) * (X 2)⁻¹ * (X 14)⁻¹) 1
  c31 : R 0 ((X 6) * (X 14) * (X 6)⁻¹ * (X 16)⁻¹) 1
  c32 : R 5878 ((X 16) * (X 14) * (X 16)⁻¹ * (X 14)⁻¹) j
  c33 : R 0 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R 709 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R 630 ((X 7) * (X 8) * (X 21)⁻¹) 1
  c36 : R 0 ((X 3) * (X 3) * (X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 10)⁻¹) 1
  c37 : R 55829 ((X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c38 : R 17603 ((X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c39 : R 229096 ((X 3) * (X 3) * (X 10)⁻¹ * (X 11) * (X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1

theorem pair {X : Fin 48 → U d} (p : 0 ≤ η) (h : Large (Bound Z η) X (-1)) :
    Half (Bound (state Z) η) (reflect X) (-1) := by
  constructor
  · change Bound (state Z) η 9878 (Arch.move X 0 3 * Arch.move X 0 0 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=8810) (b:=4467) p (by decide) h.c0 h.c1
  · change Bound (state Z) η 45104 (Arch.move X 0 3 * Arch.move X 0 4 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=32726) (b:=31038) p (by decide) h.c2 h.c3
  · change Bound (state Z) η 0 (Arch.move X 0 3 * Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 1
      10)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c4 h.c5
  · change Bound (state Z) η 73541 (Arch.move X 1 10 * Arch.move X 0 17 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0
      17)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=51893) (b:=52109) p (by decide) h.c6 h.c7
  · change Bound (state Z) η 341 (Arch.move X 0 1 * Arch.move X 0 5 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 6)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=241) (b:=241) p (by decide) h.c8 h.c9
  · change Bound (state Z) η 422 (Arch.move X 0 1 * Arch.move X 0 2 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 7)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=298) (b:=298) p (by decide) h.c10 h.c11
  · change Bound (state Z) η 152495 (Arch.move X 0 17 * Arch.move X 0 17 * Arch.move X 0 17 * (Arch.move X 0 0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=107830) (b:=107830) p (by decide) h.c12 h.c13
  · change Bound (state Z) η 0 (Arch.move X 0 0 * Arch.move X 0 0 * Arch.move X 0 0 * (Arch.move X 0 18)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c14 h.c15
  · change Bound (state Z) η 34349 (Arch.move X 0 18 * Arch.move X 0 18 * Arch.move X 0 17 * (Arch.move X 0 1)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=24288) (b:=24288) p (by decide) h.c16 h.c17
  · change Bound (state Z) η 426 (Arch.move X 0 1 * Arch.move X 0 1 * Arch.move X 0 1) 1
    simp only [Arch.move,pulse_mul]
    exact twoOne (a:=301) (b:=301) p (by decide) h.c18 h.c19
  · change Bound (state Z) η 8811 (Arch.move X 0 1 * Arch.move X 0 4 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=6230) (b:=6230) p (by decide) h.c20 h.c21
  · change Bound (state Z) η 297 (Arch.move X 0 5 * Arch.move X 0 6 * (Arch.move X 0 5)⁻¹ * (Arch.move X 0 6)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=210) (b:=210) p (by decide) h.c22 h.c23
  · change Bound (state Z) η 0 (Arch.move X 0 4 * Arch.move X 0 0 * (Arch.move X 0 4)⁻¹ * (Arch.move X 0 19)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c24 h.c25
  · change Bound (state Z) η 42220 ((Arch.move X 0 11)⁻¹ * Arch.move X 0 0 * Arch.move X 0 11 * (Arch.move X 0
      0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=29854) (b:=29854) p (by decide) h.c26 h.c27
  · change Bound (state Z) η 161685 (Arch.move X 0 11 * Arch.move X 0 4 * (Arch.move X 0 11)⁻¹ * (Arch.move X 0
      4)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=114328) (b:=114328) p (by decide) h.c28 h.c29
  · change Bound (state Z) η 0 (Arch.move X 0 7 * Arch.move X 0 2 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 20)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c30 h.c31
  · change Bound (state Z) η 8856 ((Arch.move X 0 8)⁻¹ * Arch.move X 0 2 * Arch.move X 0 8 * (Arch.move X 0 2)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=6262) (b:=6262) p (by decide) h.c32 h.c33
  · change Bound (state Z) η 0 (Arch.move X 0 1 * Arch.move X 0 8 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 9)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c34 h.c35
  · change Bound (state Z) η 30557 (Arch.move X 0 9 * Arch.move X 0 8 * (Arch.move X 0 9)⁻¹ * (Arch.move X 0 21)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=21607) (b:=21607) p (by decide) h.c36 h.c37
  · change Bound (state Z) η 329 (Arch.move X 0 7 * Arch.move X 0 8 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 8)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=232) (b:=232) p (by decide) h.c38 h.c39
  · change Bound (state Z) η 269 (Arch.move X 0 2 * Arch.move X 0 0 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 0)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=190) (b:=190) p (by decide) h.c40 h.c41
  · change Bound (state Z) η 34462 (Arch.move X 0 2 * Arch.move X 0 4 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=24368) (b:=24368) p (by decide) h.c42 h.c43
  · change Bound (state Z) η 281 (Arch.move X 0 2 * Arch.move X 0 5 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=198) (b:=198) p (by decide) h.c44 h.c45
  · change Bound (state Z) η 341 (Arch.move X 0 7 * Arch.move X 0 5 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=241) (b:=241) p (by decide) h.c46 h.c47
  · change Bound (state Z) η 0 (Arch.move X 0 2 * Arch.move X 0 6 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 15)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c48 h.c49
  · change Bound (state Z) η 34658 ((Arch.move X 0 3)⁻¹ * Arch.move X 0 11 * Arch.move X 0 3 * (Arch.move X 0
      12)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=32210) (b:=12794) p (by decide) h.c50 h.c51
  · change Bound (state Z) η 0 (Arch.move X 0 6 * Arch.move X 0 4 * (Arch.move X 0 23)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c52 h.c53
  · change Bound (state Z) η 75153 (Arch.move X 0 4 * Arch.move X 0 6 * (Arch.move X 0 23)⁻¹ * (Arch.move X 0
      13)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=53141) (b:=53141) p (by decide) h.c54 h.c55
  · change Bound (state Z) η 0 (Arch.move X 0 13 * Arch.move X 0 12 * (Arch.move X 0 22)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c56 h.c57
  · change Bound (state Z) η 9879 (Arch.move X 0 12 * Arch.move X 0 13 * (Arch.move X 0 22)⁻¹ * (Arch.move X 0
      15)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=6985) (b:=6985) p (by decide) h.c58 h.c59
  · change Bound (state Z) η 0 (Arch.move X 0 2 * Arch.move X 1 10 * (Arch.move X 0 2)⁻¹ * (Arch.move X 1
      14)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c60 h.c61
  · change Bound (state Z) η 0 (Arch.move X 0 6 * Arch.move X 1 14 * (Arch.move X 0 6)⁻¹ * (Arch.move X 1
      16)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c62 h.c63
  · change Bound (state Z) η 5878 (Arch.move X 1 16 * Arch.move X 1 14 * (Arch.move X 1 16)⁻¹ * (Arch.move X 1
      14)⁻¹) (-1)
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoNeg (a:=3930) (b:=4370) p (by decide) h.c64 h.c65
  · change Bound (state Z) η 0 ((Arch.move X 0 11)⁻¹ * Arch.move X 0 0 * (Arch.move X 0 19)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c66 h.c67
  · change Bound (state Z) η 709 ((Arch.move X 0 8)⁻¹ * Arch.move X 0 2 * (Arch.move X 0 20)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=501) (b:=501) p (by decide) h.c68 h.c69
  · change Bound (state Z) η 630 (Arch.move X 0 7 * Arch.move X 0 8 * (Arch.move X 0 21)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=445) (b:=445) p (by decide) h.c70 h.c71
  · change Bound (state Z) η 0 (Arch.move X 0 3 * Arch.move X 0 3 * Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ *
      (Arch.move X 0 3)⁻¹ * (Arch.move X 1 10)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=0) (b:=0) p (by decide) h.c72 h.c73
  · change Bound (state Z) η 55829 (Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * Arch.move X 0 0
      * Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0 4)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=42887) (b:=35742) p (by decide) h.c74 h.c75
  · change Bound (state Z) η 17603 (Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * Arch.move X 0 4
      * Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0 5)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=16374) (b:=6462) p (by decide) h.c76 h.c77
  · change Bound (state Z) η 229096 (Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * Arch.move X 0 11 *
      Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 12)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=174946) (b:=147914) p (by decide) h.c78 h.c79

#print axioms pair
end
end MIPStar.Connes.Phase3Gap.GraniteFlags

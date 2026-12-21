import Connes.Phase3Gap.PricesL2
import Deprecated.Connes.Phase3Gap.Chord

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Wing.Profile
open Phase3Gap.Panels Square Crest Arch
variable {G : Type} [Group G]

structure Large (R : ℕ → G → G → Prop) (X : Fin 48 → G) (j : G) : Prop where
  c0 : R 48 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 48 ((X 27) * (X 24) * (X 27)⁻¹ * (X 28)⁻¹) 1
  c2 : R 48 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c3 : R 48 ((X 27) * (X 28) * (X 27)⁻¹ * (X 29)⁻¹) 1
  c4 : R 48 ((X 3) * (X 10) * (X 27)⁻¹ * (X 10)⁻¹) 1
  c5 : R 48 ((X 27) * (X 34) * (X 3)⁻¹ * (X 34)⁻¹) 1
  c6 : R 48 ((X 10) * (X 41) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c7 : R 48 ((X 34) * (X 17) * (X 34)⁻¹ * (X 41)⁻¹) 1
  c8 : R 48 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c9 : R 48 ((X 25) * (X 29) * (X 25)⁻¹ * (X 30)⁻¹) 1
  c10 : R 48 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c11 : R 48 ((X 25) * (X 26) * (X 25)⁻¹ * (X 31)⁻¹) 1
  c12 : R 48 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c13 : R 48 ((X 41) * (X 41) * (X 41) * (X 24)⁻¹) 1
  c14 : R 48 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c15 : R 48 ((X 24) * (X 24) * (X 24) * (X 42)⁻¹) 1
  c16 : R 48 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c17 : R 48 ((X 42) * (X 42) * (X 41) * (X 25)⁻¹) 1
  c18 : R 48 ((X 1) * (X 1) * (X 1)) 1
  c19 : R 48 ((X 25) * (X 25) * (X 25)) 1
  c20 : R 48 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c21 : R 48 ((X 25) * (X 28) * (X 25)⁻¹ * (X 28)⁻¹) 1
  c22 : R 48 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c23 : R 48 ((X 29) * (X 30) * (X 29)⁻¹ * (X 30)⁻¹) 1
  c24 : R 48 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c25 : R 48 ((X 28) * (X 24) * (X 28)⁻¹ * (X 43)⁻¹) 1
  c26 : R 48 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c27 : R 48 ((X 35)⁻¹ * (X 24) * (X 35) * (X 24)⁻¹) 1
  c28 : R 48 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c29 : R 48 ((X 35) * (X 28) * (X 35)⁻¹ * (X 28)⁻¹) 1
  c30 : R 48 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c31 : R 48 ((X 31) * (X 26) * (X 31)⁻¹ * (X 44)⁻¹) 1
  c32 : R 48 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c33 : R 48 ((X 32)⁻¹ * (X 26) * (X 32) * (X 26)⁻¹) 1
  c34 : R 48 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c35 : R 48 ((X 25) * (X 32) * (X 25)⁻¹ * (X 33)⁻¹) 1
  c36 : R 48 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c37 : R 48 ((X 33) * (X 32) * (X 33)⁻¹ * (X 45)⁻¹) 1
  c38 : R 48 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c39 : R 48 ((X 31) * (X 32) * (X 31)⁻¹ * (X 32)⁻¹) 1
  c40 : R 48 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c41 : R 48 ((X 26) * (X 24) * (X 26)⁻¹ * (X 24)⁻¹) 1
  c42 : R 48 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c43 : R 48 ((X 26) * (X 28) * (X 26)⁻¹ * (X 28)⁻¹) 1
  c44 : R 48 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c45 : R 48 ((X 26) * (X 29) * (X 26)⁻¹ * (X 29)⁻¹) 1
  c46 : R 48 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c47 : R 48 ((X 31) * (X 29) * (X 31)⁻¹ * (X 29)⁻¹) 1
  c48 : R 48 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c49 : R 48 ((X 26) * (X 30) * (X 26)⁻¹ * (X 39)⁻¹) 1
  c50 : R 19 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c51 : R 6 ((X 27)⁻¹ * (X 35) * (X 27) * (X 36)⁻¹) 1
  c52 : R 48 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c53 : R 48 ((X 30) * (X 28) * (X 47)⁻¹) 1
  c54 : R 48 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c55 : R 48 ((X 28) * (X 30) * (X 47)⁻¹ * (X 37)⁻¹) 1
  c56 : R 48 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c57 : R 48 ((X 37) * (X 36) * (X 46)⁻¹) 1
  c58 : R 48 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c59 : R 48 ((X 36) * (X 37) * (X 46)⁻¹ * (X 39)⁻¹) 1
  c60 : R 48 ((X 2) * (X 10) * (X 26)⁻¹ * (X 14)⁻¹) 1
  c61 : R 48 ((X 26) * (X 34) * (X 2)⁻¹ * (X 38)⁻¹) 1
  c62 : R 48 ((X 6) * (X 14) * (X 30)⁻¹ * (X 16)⁻¹) 1
  c63 : R 48 ((X 30) * (X 38) * (X 6)⁻¹ * (X 40)⁻¹) 1
  c64 : R 48 ((X 16) * (X 38) * (X 40)⁻¹ * (X 14)⁻¹) j
  c65 : R 48 ((X 40) * (X 14) * (X 16)⁻¹ * (X 38)⁻¹) j
  c66 : R 48 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c67 : R 48 ((X 35)⁻¹ * (X 24) * (X 43)⁻¹) 1
  c68 : R 48 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c69 : R 48 ((X 32)⁻¹ * (X 26) * (X 44)⁻¹) 1
  c70 : R 48 ((X 7) * (X 8) * (X 21)⁻¹) 1
  c71 : R 48 ((X 31) * (X 32) * (X 45)⁻¹) 1
  c72 : R 48 ((X 3) * (X 3) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 10)⁻¹) 1
  c73 : R 48 ((X 27) * (X 27) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 34)⁻¹) 1
  c74 : R 48 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 24) * (X 27) * (X 27) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c75 : R 48 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 34)⁻¹ * (X 28)⁻¹) 1
  c76 : R 48 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 28) * (X 27) * (X 27) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c77 : R 48 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 34)⁻¹ * (X 29)⁻¹) 1
  c78 : R 91 ((X 3) * (X 3) * (X 34)⁻¹ * (X 35) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1
  c79 : R 79 ((X 27) * (X 27) * (X 10)⁻¹ * (X 11) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 36)⁻¹) 1

noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem pair {X : Fin 48 → U d} (p : 0 ≤ η) (h : Large (Bound Z η) X (-1)) :
    Small (Bound (state Z) η) (reflect X) (-1) := by
  constructor
  · change Bound (state Z) η 72 (Arch.move X 0 3 * Arch.move X 0 0 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c0 h.c1
  · change Bound (state Z) η 72 (Arch.move X 0 3 * Arch.move X 0 4 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c2 h.c3
  · change Bound (state Z) η 72 (Arch.move X 0 3 * Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 1
      10)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c4 h.c5
  · change Bound (state Z) η 72 (Arch.move X 1 10 * Arch.move X 0 17 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0
      17)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c6 h.c7
  · change Bound (state Z) η 72 (Arch.move X 0 1 * Arch.move X 0 5 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 6)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c8 h.c9
  · change Bound (state Z) η 72 (Arch.move X 0 1 * Arch.move X 0 2 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 7)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c10 h.c11
  · change Bound (state Z) η 72 (Arch.move X 0 17 * Arch.move X 0 17 * Arch.move X 0 17 * (Arch.move X 0 0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c12 h.c13
  · change Bound (state Z) η 72 (Arch.move X 0 0 * Arch.move X 0 0 * Arch.move X 0 0 * (Arch.move X 0 18)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c14 h.c15
  · change Bound (state Z) η 72 (Arch.move X 0 18 * Arch.move X 0 18 * Arch.move X 0 17 * (Arch.move X 0 1)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c16 h.c17
  · change Bound (state Z) η 72 (Arch.move X 0 1 * Arch.move X 0 1 * Arch.move X 0 1) 1
    simp only [Arch.move,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c18 h.c19
  · change Bound (state Z) η 72 (Arch.move X 0 1 * Arch.move X 0 4 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c20 h.c21
  · change Bound (state Z) η 72 (Arch.move X 0 5 * Arch.move X 0 6 * (Arch.move X 0 5)⁻¹ * (Arch.move X 0 6)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c22 h.c23
  · change Bound (state Z) η 72 (Arch.move X 0 4 * Arch.move X 0 0 * (Arch.move X 0 4)⁻¹ * (Arch.move X 0 19)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c24 h.c25
  · change Bound (state Z) η 72 ((Arch.move X 0 11)⁻¹ * Arch.move X 0 0 * Arch.move X 0 11 * (Arch.move X 0
      0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c26 h.c27
  · change Bound (state Z) η 72 (Arch.move X 0 11 * Arch.move X 0 4 * (Arch.move X 0 11)⁻¹ * (Arch.move X 0
      4)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c28 h.c29
  · change Bound (state Z) η 72 (Arch.move X 0 7 * Arch.move X 0 2 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 20)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c30 h.c31
  · change Bound (state Z) η 72 ((Arch.move X 0 8)⁻¹ * Arch.move X 0 2 * Arch.move X 0 8 * (Arch.move X 0 2)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c32 h.c33
  · change Bound (state Z) η 72 (Arch.move X 0 1 * Arch.move X 0 8 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 9)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c34 h.c35
  · change Bound (state Z) η 72 (Arch.move X 0 9 * Arch.move X 0 8 * (Arch.move X 0 9)⁻¹ * (Arch.move X 0 21)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c36 h.c37
  · change Bound (state Z) η 72 (Arch.move X 0 7 * Arch.move X 0 8 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 8)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c38 h.c39
  · change Bound (state Z) η 72 (Arch.move X 0 2 * Arch.move X 0 0 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 0)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c40 h.c41
  · change Bound (state Z) η 72 (Arch.move X 0 2 * Arch.move X 0 4 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c42 h.c43
  · change Bound (state Z) η 72 (Arch.move X 0 2 * Arch.move X 0 5 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c44 h.c45
  · change Bound (state Z) η 72 (Arch.move X 0 7 * Arch.move X 0 5 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c46 h.c47
  · change Bound (state Z) η 72 (Arch.move X 0 2 * Arch.move X 0 6 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 15)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c48 h.c49
  · change Bound (state Z) η 20 ((Arch.move X 0 3)⁻¹ * Arch.move X 0 11 * Arch.move X 0 3 * (Arch.move X 0
      12)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=19) (b:=6) p (by decide) h.c50 h.c51
  · change Bound (state Z) η 72 (Arch.move X 0 6 * Arch.move X 0 4 * (Arch.move X 0 23)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c52 h.c53
  · change Bound (state Z) η 72 (Arch.move X 0 4 * Arch.move X 0 6 * (Arch.move X 0 23)⁻¹ * (Arch.move X 0
      13)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c54 h.c55
  · change Bound (state Z) η 72 (Arch.move X 0 13 * Arch.move X 0 12 * (Arch.move X 0 22)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c56 h.c57
  · change Bound (state Z) η 72 (Arch.move X 0 12 * Arch.move X 0 13 * (Arch.move X 0 22)⁻¹ * (Arch.move X 0
      15)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c58 h.c59
  · change Bound (state Z) η 72 (Arch.move X 0 2 * Arch.move X 1 10 * (Arch.move X 0 2)⁻¹ * (Arch.move X 1
      14)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c60 h.c61
  · change Bound (state Z) η 72 (Arch.move X 0 6 * Arch.move X 1 14 * (Arch.move X 0 6)⁻¹ * (Arch.move X 1
      16)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c62 h.c63
  · change Bound (state Z) η 72 (Arch.move X 1 16 * Arch.move X 1 14 * (Arch.move X 1 16)⁻¹ * (Arch.move X 1
      14)⁻¹) (-1)
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoNeg (a:=48) (b:=48) p (by decide) h.c64 h.c65
  · change Bound (state Z) η 72 ((Arch.move X 0 11)⁻¹ * Arch.move X 0 0 * (Arch.move X 0 19)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c66 h.c67
  · change Bound (state Z) η 72 ((Arch.move X 0 8)⁻¹ * Arch.move X 0 2 * (Arch.move X 0 20)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c68 h.c69
  · change Bound (state Z) η 72 (Arch.move X 0 7 * Arch.move X 0 8 * (Arch.move X 0 21)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c70 h.c71
  · change Bound (state Z) η 72 (Arch.move X 0 3 * Arch.move X 0 3 * Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ *
      (Arch.move X 0 3)⁻¹ * (Arch.move X 1 10)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c72 h.c73
  · change Bound (state Z) η 72 (Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * Arch.move X 0 0
      * Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0 4)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c74 h.c75
  · change Bound (state Z) η 72 (Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * Arch.move X 0 4
      * Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0 5)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=48) (b:=48) p (by decide) h.c76 h.c77
  · change Bound (state Z) η 121 (Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * Arch.move X 0 11 *
      Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 12)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=91) (b:=79) p (by decide) h.c78 h.c79

end
end MIPStar.Connes.Phase3Wing.Profile

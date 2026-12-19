import Connes.Phase3Gap.EstuaryMerge
import Connes.Phase3Gap.PricesL2

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Gap.EstuaryFlags
open Square Crest Arch Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {G : Type} [Group G]

structure Half (R : ℕ → G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c0 : R 185053 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 345969 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c2 : R 1026 ((X 3) * (X 10) * (X 3)⁻¹ * (X 10)⁻¹) 1
  c3 : R 168580 ((X 10) * (X 17) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c4 : R 2210 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c5 : R 9954 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c6 : R 374258 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c7 : R 1026 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c8 : R 315073 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c9 : R 593825 ((X 1) * (X 1) * (X 1)) 1
  c10 : R 65126 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c11 : R 17533 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c12 : R 1026 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c13 : R 788459 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c14 : R 2980495 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c15 : R 1026 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R 11881 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R 1026 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R 121244 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c19 : R 1985 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c20 : R 125597 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c21 : R 276235 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c22 : R 2764 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c23 : R 1740 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c24 : R 1026 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c25 : R 406687 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c26 : R 1026 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c27 : R 576969 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c28 : R 1026 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c29 : R 533712 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c30 : R 1026 ((X 2) * (X 10) * (X 2)⁻¹ * (X 14)⁻¹) 1
  c31 : R 1026 ((X 6) * (X 14) * (X 6)⁻¹ * (X 16)⁻¹) 1
  c32 : R 24991 ((X 16) * (X 14) * (X 16)⁻¹ * (X 14)⁻¹) j
  c33 : R 1026 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R 4471 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R 1628 ((X 7) * (X 8) * (X 21)⁻¹) 1
  c36 : R 1026 ((X 3) * (X 3) * (X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 10)⁻¹) 1
  c37 : R 373616 ((X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c38 : R 204699 ((X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c39 : R 1825016 ((X 3) * (X 3) * (X 10)⁻¹ * (X 11) * (X 10) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1

theorem pair {X : Fin 48 → U d} (p : 0 ≤ η) (h : EstuaryMerge.Combined (Bound Z η) X (-1)) :
    Half (Bound (state Z) η) (reflect X) (-1) := by
  constructor
  · change Bound (state Z) η 185053 (Arch.move X 0 3 * Arch.move X 0 0 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=135037) (b:=126528) p (by decide) h.c0 h.c1
  · change Bound (state Z) η 345969 (Arch.move X 0 3 * Arch.move X 0 4 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=246319) (b:=242943) p (by decide) h.c2 h.c3
  · change Bound (state Z) η 1026 (Arch.move X 0 3 * Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 1
      10)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c4 h.c5
  · change Bound (state Z) η 168580 (Arch.move X 1 10 * Arch.move X 0 17 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0
      17)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=119124) (b:=119283) p (by decide) h.c6 h.c7
  · change Bound (state Z) η 2210 (Arch.move X 0 1 * Arch.move X 0 5 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 6)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=1562) (b:=1562) p (by decide) h.c8 h.c9
  · change Bound (state Z) η 9954 (Arch.move X 0 1 * Arch.move X 0 2 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 7)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=7038) (b:=7038) p (by decide) h.c10 h.c11
  · change Bound (state Z) η 374258 (Arch.move X 0 17 * Arch.move X 0 17 * Arch.move X 0 17 * (Arch.move X 0 0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=264640) (b:=264640) p (by decide) h.c12 h.c13
  · change Bound (state Z) η 1026 (Arch.move X 0 0 * Arch.move X 0 0 * Arch.move X 0 0 * (Arch.move X 0 18)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c14 h.c15
  · change Bound (state Z) η 315073 (Arch.move X 0 18 * Arch.move X 0 18 * Arch.move X 0 17 * (Arch.move X 0 1)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=222790) (b:=222790) p (by decide) h.c16 h.c17
  · change Bound (state Z) η 593825 (Arch.move X 0 1 * Arch.move X 0 1 * Arch.move X 0 1) 1
    simp only [Arch.move,pulse_mul]
    exact twoOne (a:=419897) (b:=419897) p (by decide) h.c18 h.c19
  · change Bound (state Z) η 65126 (Arch.move X 0 1 * Arch.move X 0 4 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=46051) (b:=46051) p (by decide) h.c20 h.c21
  · change Bound (state Z) η 17533 (Arch.move X 0 5 * Arch.move X 0 6 * (Arch.move X 0 5)⁻¹ * (Arch.move X 0 6)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=12397) (b:=12397) p (by decide) h.c22 h.c23
  · change Bound (state Z) η 1026 (Arch.move X 0 4 * Arch.move X 0 0 * (Arch.move X 0 4)⁻¹ * (Arch.move X 0 19)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c24 h.c25
  · change Bound (state Z) η 788459 ((Arch.move X 0 11)⁻¹ * Arch.move X 0 0 * Arch.move X 0 11 * (Arch.move X 0
      0)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=557524) (b:=557524) p (by decide) h.c26 h.c27
  · change Bound (state Z) η 2980495 (Arch.move X 0 11 * Arch.move X 0 4 * (Arch.move X 0 11)⁻¹ * (Arch.move X 0
      4)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=2107528) (b:=2107528) p (by decide) h.c28 h.c29
  · change Bound (state Z) η 1026 (Arch.move X 0 7 * Arch.move X 0 2 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 20)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c30 h.c31
  · change Bound (state Z) η 11881 ((Arch.move X 0 8)⁻¹ * Arch.move X 0 2 * Arch.move X 0 8 * (Arch.move X 0 2)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=8401) (b:=8401) p (by decide) h.c32 h.c33
  · change Bound (state Z) η 1026 (Arch.move X 0 1 * Arch.move X 0 8 * (Arch.move X 0 1)⁻¹ * (Arch.move X 0 9)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c34 h.c35
  · change Bound (state Z) η 121244 (Arch.move X 0 9 * Arch.move X 0 8 * (Arch.move X 0 9)⁻¹ * (Arch.move X 0 21)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=85732) (b:=85732) p (by decide) h.c36 h.c37
  · change Bound (state Z) η 1985 (Arch.move X 0 7 * Arch.move X 0 8 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 8)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=1403) (b:=1403) p (by decide) h.c38 h.c39
  · change Bound (state Z) η 125597 (Arch.move X 0 2 * Arch.move X 0 0 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 0)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=88810) (b:=88810) p (by decide) h.c40 h.c41
  · change Bound (state Z) η 276235 (Arch.move X 0 2 * Arch.move X 0 4 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 4)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=195327) (b:=195327) p (by decide) h.c42 h.c43
  · change Bound (state Z) η 2764 (Arch.move X 0 2 * Arch.move X 0 5 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=1954) (b:=1954) p (by decide) h.c44 h.c45
  · change Bound (state Z) η 1740 (Arch.move X 0 7 * Arch.move X 0 5 * (Arch.move X 0 7)⁻¹ * (Arch.move X 0 5)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=1230) (b:=1230) p (by decide) h.c46 h.c47
  · change Bound (state Z) η 1026 (Arch.move X 0 2 * Arch.move X 0 6 * (Arch.move X 0 2)⁻¹ * (Arch.move X 0 15)⁻¹)
      1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c48 h.c49
  · change Bound (state Z) η 406687 ((Arch.move X 0 3)⁻¹ * Arch.move X 0 11 * Arch.move X 0 3 * (Arch.move X 0
      12)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=304988) (b:=269028) p (by decide) h.c50 h.c51
  · change Bound (state Z) η 1026 (Arch.move X 0 6 * Arch.move X 0 4 * (Arch.move X 0 23)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c52 h.c53
  · change Bound (state Z) η 576969 (Arch.move X 0 4 * Arch.move X 0 6 * (Arch.move X 0 23)⁻¹ * (Arch.move X 0
      13)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=407978) (b:=407978) p (by decide) h.c54 h.c55
  · change Bound (state Z) η 1026 (Arch.move X 0 13 * Arch.move X 0 12 * (Arch.move X 0 22)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c56 h.c57
  · change Bound (state Z) η 533712 (Arch.move X 0 12 * Arch.move X 0 13 * (Arch.move X 0 22)⁻¹ * (Arch.move X 0
      15)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=377391) (b:=377391) p (by decide) h.c58 h.c59
  · change Bound (state Z) η 1026 (Arch.move X 0 2 * Arch.move X 1 10 * (Arch.move X 0 2)⁻¹ * (Arch.move X 1
      14)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c60 h.c61
  · change Bound (state Z) η 1026 (Arch.move X 0 6 * Arch.move X 1 14 * (Arch.move X 0 6)⁻¹ * (Arch.move X 1
      16)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c62 h.c63
  · change Bound (state Z) η 24991 (Arch.move X 1 16 * Arch.move X 1 14 * (Arch.move X 1 16)⁻¹ * (Arch.move X 1
      14)⁻¹) (-1)
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoNeg (a:=16487) (b:=18781) p (by decide) h.c64 h.c65
  · change Bound (state Z) η 1026 ((Arch.move X 0 11)⁻¹ * Arch.move X 0 0 * (Arch.move X 0 19)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c66 h.c67
  · change Bound (state Z) η 4471 ((Arch.move X 0 8)⁻¹ * Arch.move X 0 2 * (Arch.move X 0 20)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=3161) (b:=3161) p (by decide) h.c68 h.c69
  · change Bound (state Z) η 1628 (Arch.move X 0 7 * Arch.move X 0 8 * (Arch.move X 0 21)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=1151) (b:=1151) p (by decide) h.c70 h.c71
  · change Bound (state Z) η 1026 (Arch.move X 0 3 * Arch.move X 0 3 * Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ *
      (Arch.move X 0 3)⁻¹ * (Arch.move X 1 10)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=725) (b:=725) p (by decide) h.c72 h.c73
  · change Bound (state Z) η 373616 (Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * Arch.move X 0 0
      * Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0 4)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=270371) (b:=257853) p (by decide) h.c74 h.c75
  · change Bound (state Z) η 204699 (Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * Arch.move X 0 4
      * Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * (Arch.move X 0 5)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=153789) (b:=135094) p (by decide) h.c76 h.c77
  · change Bound (state Z) η 1825016 (Arch.move X 0 3 * Arch.move X 0 3 * (Arch.move X 1 10)⁻¹ * Arch.move X 0 11 *
      Arch.move X 1 10 * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 3)⁻¹ * (Arch.move X 0 12)⁻¹) 1
    simp only [Arch.move,pulse_inv,pulse_mul]
    exact twoOne (a:=1315290) (b:=1265186) p (by decide) h.c78 h.c79

#print axioms pair
end
end MIPStar.Connes.Phase3Gap.EstuaryFlags

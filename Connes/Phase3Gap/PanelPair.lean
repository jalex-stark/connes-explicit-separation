import Connes.Phase3Gap.PricesL2

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Gap.Panels
open Square Crest Arch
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
    exact twoOne (a:=13) (b:=13) p (by decide) h.c50 h.c51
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

#print axioms pair
end
end MIPStar.Connes.Phase3Gap.Panels

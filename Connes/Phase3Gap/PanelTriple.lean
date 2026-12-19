import Connes.Phase3Gap.PanelPair

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Gap.Panels
open Square Crest Narrow
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem stillOne {x : U d} (p : 0 ≤ η) (h : Bound Z η 72 x 1) :
    Bound (state Z) η 126 (still x) 1 :=
  threeOne (a:=72) (b:=72) (c:=72) (f:=fun _ => x) p (by decide) h h h

theorem stillNeg {x : U d} (p : 0 ≤ η) (h : Bound Z η 72 x (-1)) :
    Bound (state Z) η 126 (still x) (-1) :=
  threeNeg (a:=72) (b:=72) (c:=72) (f:=fun _ => x) p (by decide) h h h

theorem trip {X : Fin 24 → U d} (p : 0 ≤ η) (h : Small (Bound Z η) X (-1)) :
    Scheme (Bound (state Z) η 126) (tripleX X) (-1) := by
  constructor
  · change Bound (state Z) η 126
      (cycle X * still (X 0) * (cycle X)⁻¹ * (still (X 4))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=72) (b:=72) (c:=72) p (by decide) ?_ ?_ ?_
    · exact h.c0
    · exact h.c0
    · change Bound Z η 72 (last X * X 0 * (last X)⁻¹ * (X 4)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c37
  · change Bound (state Z) η 126
      (cycle X * still (X 4) * (cycle X)⁻¹ * (still (X 5))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=72) (b:=72) (c:=72) p (by decide) ?_ ?_ ?_
    · exact h.c1
    · exact h.c1
    · change Bound Z η 72 (last X * X 4 * (last X)⁻¹ * (X 5)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c38
  · change Bound (state Z) η 126
      (cycle X * cycle X * cycle X * (still (X 10))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=72) (b:=72) (c:=72) p (by decide) ?_ ?_ ?_
    · change Bound Z η 72 (X 3 * X 3 * last X * (X 10)⁻¹) 1
      simpa only [last,mul_assoc] using h.c36
    · change Bound Z η 72 (X 3 * last X * X 3 * (X 10)⁻¹) 1
      simpa only [last,mul_assoc,inv_mul_cancel_left] using h.c2
    · change Bound Z η 72 (last X * X 3 * X 3 * (X 10)⁻¹) 1
      rw [show last X * X 3 * X 3 * (X 10)⁻¹ = 1 by unfold last; group]
      exact (Bound.same _ _ _).weaken (by decide) p
  · change Bound (state Z) η 126
      (still (X 10) * still (X 17) * (still (X 10))⁻¹ * (still (X 17))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c3
  · change Bound (state Z) η 126
      (still (X 1) * still (X 5) * (still (X 1))⁻¹ * (still (X 6))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c4
  · change Bound (state Z) η 126
      (still (X 1) * still (X 2) * (still (X 1))⁻¹ * (still (X 7))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c5
  · change Bound (state Z) η 126
      (still (X 17) * still (X 17) * still (X 17) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c6
  · change Bound (state Z) η 126
      (still (X 0) * still (X 0) * still (X 0) * (still (X 18))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c7
  · change Bound (state Z) η 126
      (still (X 18) * still (X 18) * still (X 17) * (still (X 1))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c8
  · change Bound (state Z) η 126
      (still (X 1) * still (X 1) * still (X 1)) 1
    rw [still_mul,still_mul]
    exact stillOne p h.c9
  · change Bound (state Z) η 126
      (still (X 1) * still (X 4) * (still (X 1))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c10
  · change Bound (state Z) η 126
      (still (X 5) * still (X 6) * (still (X 5))⁻¹ * (still (X 6))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c11
  · change Bound (state Z) η 126
      (still (X 4) * still (X 0) * (still (X 4))⁻¹ * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c12
  · change Bound (state Z) η 126
      ((still (X 11))⁻¹ * still (X 0) * still (X 11) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c13
  · change Bound (state Z) η 126
      (still (X 11) * still (X 4) * (still (X 11))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c14
  · change Bound (state Z) η 126
      (still (X 7) * still (X 2) * (still (X 7))⁻¹ * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c15
  · change Bound (state Z) η 126
      ((still (X 8))⁻¹ * still (X 2) * still (X 8) * (still (X 2))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c16
  · change Bound (state Z) η 126
      (still (X 1) * still (X 8) * (still (X 1))⁻¹ * (still (X 9))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c17
  · change Bound (state Z) η 126
      (still (X 9) * still (X 8) * (still (X 9))⁻¹ * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c18
  · change Bound (state Z) η 126
      (still (X 7) * still (X 8) * (still (X 7))⁻¹ * (still (X 8))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c19
  · change Bound (state Z) η 126
      (still (X 2) * still (X 0) * (still (X 2))⁻¹ * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c20
  · change Bound (state Z) η 126
      (still (X 2) * still (X 4) * (still (X 2))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c21
  · change Bound (state Z) η 126
      (still (X 2) * still (X 5) * (still (X 2))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c22
  · change Bound (state Z) η 126
      (still (X 7) * still (X 5) * (still (X 7))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c23
  · change Bound (state Z) η 126
      (still (X 2) * still (X 6) * (still (X 2))⁻¹ * (still (X 15))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c24
  · change Bound (state Z) η 126
      ((cycle X)⁻¹ * still (X 11) * cycle X * (still (X 12))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=121) (b:=20) (c:=20) p (by decide) ?_ ?_ ?_
    · change Bound Z η 121 ((last X)⁻¹ * X 11 * last X * (X 12)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c39
    · exact h.c25
    · exact h.c25
  · change Bound (state Z) η 126
      (still (X 6) * still (X 4) * (still (X 23))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c26
  · change Bound (state Z) η 126
      (still (X 4) * still (X 6) * (still (X 23))⁻¹ * (still (X 13))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c27
  · change Bound (state Z) η 126
      (still (X 13) * still (X 12) * (still (X 22))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c28
  · change Bound (state Z) η 126
      (still (X 12) * still (X 13) * (still (X 22))⁻¹ * (still (X 15))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c29
  · change Bound (state Z) η 126
      (still (X 2) * still (X 10) * (still (X 2))⁻¹ * (still (X 14))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c30
  · change Bound (state Z) η 126
      (still (X 6) * still (X 14) * (still (X 6))⁻¹ * (still (X 16))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c31
  · change Bound (state Z) η 126
      (still (X 16) * still (X 14) * (still (X 16))⁻¹ * (still (X 14))⁻¹) (-1)
    simp only [still_inv,still_mul]
    exact stillNeg p h.c32
  · change Bound (state Z) η 126
      ((still (X 11))⁻¹ * still (X 0) * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c33
  · change Bound (state Z) η 126
      ((still (X 8))⁻¹ * still (X 2) * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c34
  · change Bound (state Z) η 126
      (still (X 7) * still (X 8) * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne p h.c35

#print axioms trip
end
end MIPStar.Connes.Phase3Gap.Panels

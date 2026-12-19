import Connes.Phase3Gap.GranitePair

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Gap.GraniteFlags
open Square Crest Narrow Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {G : Type} [Group G]

structure Full (R : ℕ → G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c0 : R 57551 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 66172 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c2 : R 0 ((X 3) * (X 3) * (X 3) * (X 10)⁻¹) 1
  c3 : R 127377 ((X 10) * (X 17) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c4 : R 591 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c5 : R 731 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c6 : R 264130 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c7 : R 0 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c8 : R 59495 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c9 : R 738 ((X 1) * (X 1) * (X 1)) 1
  c10 : R 15262 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c11 : R 515 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c12 : R 0 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c13 : R 73128 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c14 : R 280047 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c15 : R 0 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R 15340 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R 0 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R 52927 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c19 : R 570 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c20 : R 466 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c21 : R 59690 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c22 : R 487 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c23 : R 591 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c24 : R 0 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c25 : R 234281 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c26 : R 0 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c27 : R 130169 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c28 : R 0 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c29 : R 17111 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c30 : R 0 ((X 2) * (X 10) * (X 2)⁻¹ * (X 14)⁻¹) 1
  c31 : R 0 ((X 6) * (X 14) * (X 6)⁻¹ * (X 16)⁻¹) 1
  c32 : R 10181 ((X 16) * (X 14) * (X 16)⁻¹ * (X 14)⁻¹) j
  c33 : R 0 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R 1229 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R 1092 ((X 7) * (X 8) * (X 21)⁻¹) 1

theorem stillOne {x : U d} {a b : ℕ} (e : a^2+a^2+a^2 ≤ b^2) (p : 0 ≤ η) (h : Bound Z η a x 1) :
    Bound (state Z) η b (still x) 1 :=
  threeOne (a:=a) (b:=a) (c:=a) (f:=fun _ => x) p e h h h

theorem stillNeg {x : U d} {a b : ℕ} (e : a^2+a^2+a^2 ≤ b^2) (p : 0 ≤ η) (h : Bound Z η a x (-1)) :
    Bound (state Z) η b (still x) (-1) :=
  threeNeg (a:=a) (b:=a) (c:=a) (f:=fun _ => x) p e h h h

theorem trip {X : Fin 24 → U d} (p : 0 ≤ η) (h : Half (Bound Z η) X (-1)) :
    Full (Bound (state Z) η) (tripleX X) (-1) := by
  constructor
  · change Bound (state Z) η 57551
      (cycle X * still (X 0) * (cycle X)⁻¹ * (still (X 4))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=9878) (b:=9878) (c:=55829) p (by decide) ?_ ?_ ?_
    · exact h.c0
    · exact h.c0
    · change Bound Z η 55829 (last X * X 0 * (last X)⁻¹ * (X 4)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c37
  · change Bound (state Z) η 66172
      (cycle X * still (X 4) * (cycle X)⁻¹ * (still (X 5))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=45104) (b:=45104) (c:=17603) p (by decide) ?_ ?_ ?_
    · exact h.c1
    · exact h.c1
    · change Bound Z η 17603 (last X * X 4 * (last X)⁻¹ * (X 5)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c38
  · change Bound (state Z) η 0
      (cycle X * cycle X * cycle X * (still (X 10))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=0) (b:=0) (c:=0) p (by decide) ?_ ?_ ?_
    · change Bound Z η 0 (X 3 * X 3 * last X * (X 10)⁻¹) 1
      simpa only [last,mul_assoc] using h.c36
    · change Bound Z η 0 (X 3 * last X * X 3 * (X 10)⁻¹) 1
      simpa only [last,mul_assoc,inv_mul_cancel_left] using h.c2
    · change Bound Z η 0 (last X * X 3 * X 3 * (X 10)⁻¹) 1
      rw [show last X * X 3 * X 3 * (X 10)⁻¹ = 1 by unfold last; group]
      exact (Bound.same _ _ _).weaken (by decide) p
  · change Bound (state Z) η 127377
      (still (X 10) * still (X 17) * (still (X 10))⁻¹ * (still (X 17))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=73541) (by decide) p h.c3
  · change Bound (state Z) η 591
      (still (X 1) * still (X 5) * (still (X 1))⁻¹ * (still (X 6))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=341) (by decide) p h.c4
  · change Bound (state Z) η 731
      (still (X 1) * still (X 2) * (still (X 1))⁻¹ * (still (X 7))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=422) (by decide) p h.c5
  · change Bound (state Z) η 264130
      (still (X 17) * still (X 17) * still (X 17) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=152495) (by decide) p h.c6
  · change Bound (state Z) η 0
      (still (X 0) * still (X 0) * still (X 0) * (still (X 18))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c7
  · change Bound (state Z) η 59495
      (still (X 18) * still (X 18) * still (X 17) * (still (X 1))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=34349) (by decide) p h.c8
  · change Bound (state Z) η 738
      (still (X 1) * still (X 1) * still (X 1)) 1
    rw [still_mul,still_mul]
    exact stillOne (a:=426) (by decide) p h.c9
  · change Bound (state Z) η 15262
      (still (X 1) * still (X 4) * (still (X 1))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=8811) (by decide) p h.c10
  · change Bound (state Z) η 515
      (still (X 5) * still (X 6) * (still (X 5))⁻¹ * (still (X 6))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=297) (by decide) p h.c11
  · change Bound (state Z) η 0
      (still (X 4) * still (X 0) * (still (X 4))⁻¹ * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c12
  · change Bound (state Z) η 73128
      ((still (X 11))⁻¹ * still (X 0) * still (X 11) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=42220) (by decide) p h.c13
  · change Bound (state Z) η 280047
      (still (X 11) * still (X 4) * (still (X 11))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=161685) (by decide) p h.c14
  · change Bound (state Z) η 0
      (still (X 7) * still (X 2) * (still (X 7))⁻¹ * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c15
  · change Bound (state Z) η 15340
      ((still (X 8))⁻¹ * still (X 2) * still (X 8) * (still (X 2))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=8856) (by decide) p h.c16
  · change Bound (state Z) η 0
      (still (X 1) * still (X 8) * (still (X 1))⁻¹ * (still (X 9))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c17
  · change Bound (state Z) η 52927
      (still (X 9) * still (X 8) * (still (X 9))⁻¹ * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=30557) (by decide) p h.c18
  · change Bound (state Z) η 570
      (still (X 7) * still (X 8) * (still (X 7))⁻¹ * (still (X 8))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=329) (by decide) p h.c19
  · change Bound (state Z) η 466
      (still (X 2) * still (X 0) * (still (X 2))⁻¹ * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=269) (by decide) p h.c20
  · change Bound (state Z) η 59690
      (still (X 2) * still (X 4) * (still (X 2))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=34462) (by decide) p h.c21
  · change Bound (state Z) η 487
      (still (X 2) * still (X 5) * (still (X 2))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=281) (by decide) p h.c22
  · change Bound (state Z) η 591
      (still (X 7) * still (X 5) * (still (X 7))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=341) (by decide) p h.c23
  · change Bound (state Z) η 0
      (still (X 2) * still (X 6) * (still (X 2))⁻¹ * (still (X 15))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c24
  · change Bound (state Z) η 234281
      ((cycle X)⁻¹ * still (X 11) * cycle X * (still (X 12))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=229096) (b:=34658) (c:=34658) p (by decide) ?_ ?_ ?_
    · change Bound Z η 229096 ((last X)⁻¹ * X 11 * last X * (X 12)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c39
    · exact h.c25
    · exact h.c25
  · change Bound (state Z) η 0
      (still (X 6) * still (X 4) * (still (X 23))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c26
  · change Bound (state Z) η 130169
      (still (X 4) * still (X 6) * (still (X 23))⁻¹ * (still (X 13))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=75153) (by decide) p h.c27
  · change Bound (state Z) η 0
      (still (X 13) * still (X 12) * (still (X 22))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c28
  · change Bound (state Z) η 17111
      (still (X 12) * still (X 13) * (still (X 22))⁻¹ * (still (X 15))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=9879) (by decide) p h.c29
  · change Bound (state Z) η 0
      (still (X 2) * still (X 10) * (still (X 2))⁻¹ * (still (X 14))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c30
  · change Bound (state Z) η 0
      (still (X 6) * still (X 14) * (still (X 6))⁻¹ * (still (X 16))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c31
  · change Bound (state Z) η 10181
      (still (X 16) * still (X 14) * (still (X 16))⁻¹ * (still (X 14))⁻¹) (-1)
    simp only [still_inv,still_mul]
    exact stillNeg (a:=5878) (by decide) p h.c32
  · change Bound (state Z) η 0
      ((still (X 11))⁻¹ * still (X 0) * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=0) (by decide) p h.c33
  · change Bound (state Z) η 1229
      ((still (X 8))⁻¹ * still (X 2) * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=709) (by decide) p h.c34
  · change Bound (state Z) η 1092
      (still (X 7) * still (X 8) * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=630) (by decide) p h.c35

#print axioms trip
end
end MIPStar.Connes.Phase3Gap.GraniteFlags

import Connes.Phase3Gap.EstuaryPair

/-! Carry the individual budgets through the signed substitutions. -/
namespace MIPStar.Connes.Phase3Gap.EstuaryFlags
open Square Crest Narrow Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {G : Type} [Group G]

structure Full (R : ℕ → G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c0 : R 456156 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 530369 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c2 : R 1451 ((X 3) * (X 3) * (X 3) * (X 10)⁻¹) 1
  c3 : R 291990 ((X 10) * (X 17) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c4 : R 3828 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c5 : R 17241 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c6 : R 648234 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c7 : R 1778 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c8 : R 545723 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c9 : R 1028536 ((X 1) * (X 1) * (X 1)) 1
  c10 : R 112802 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c11 : R 30369 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c12 : R 1778 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c13 : R 1365652 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c14 : R 5162369 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c15 : R 1778 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R 20579 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R 1778 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R 210001 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c19 : R 3439 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c20 : R 217541 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c21 : R 478454 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c22 : R 4788 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c23 : R 3014 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c24 : R 1778 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c25 : R 1913498 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c26 : R 1778 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c27 : R 999340 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c28 : R 1778 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c29 : R 924417 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c30 : R 1778 ((X 2) * (X 10) * (X 2)⁻¹ * (X 14)⁻¹) 1
  c31 : R 1778 ((X 6) * (X 14) * (X 6)⁻¹ * (X 16)⁻¹) 1
  c32 : R 43286 ((X 16) * (X 14) * (X 16)⁻¹ * (X 14)⁻¹) j
  c33 : R 1778 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R 7744 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R 2820 ((X 7) * (X 8) * (X 21)⁻¹) 1

theorem stillOne {x : U d} {a b : ℕ} (e : a^2+a^2+a^2 ≤ b^2) (p : 0 ≤ η) (h : Bound Z η a x 1) :
    Bound (state Z) η b (still x) 1 :=
  threeOne (a:=a) (b:=a) (c:=a) (f:=fun _ => x) p e h h h

theorem stillNeg {x : U d} {a b : ℕ} (e : a^2+a^2+a^2 ≤ b^2) (p : 0 ≤ η) (h : Bound Z η a x (-1)) :
    Bound (state Z) η b (still x) (-1) :=
  threeNeg (a:=a) (b:=a) (c:=a) (f:=fun _ => x) p e h h h

theorem trip {X : Fin 24 → U d} (p : 0 ≤ η) (h : Half (Bound Z η) X (-1)) :
    Full (Bound (state Z) η) (tripleX X) (-1) := by
  constructor
  · change Bound (state Z) η 456156
      (cycle X * still (X 0) * (cycle X)⁻¹ * (still (X 4))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=185053) (b:=185053) (c:=373616) p (by decide) ?_ ?_ ?_
    · exact h.c0
    · exact h.c0
    · change Bound Z η 373616 (last X * X 0 * (last X)⁻¹ * (X 4)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c37
  · change Bound (state Z) η 530369
      (cycle X * still (X 4) * (cycle X)⁻¹ * (still (X 5))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=345969) (b:=345969) (c:=204699) p (by decide) ?_ ?_ ?_
    · exact h.c1
    · exact h.c1
    · change Bound Z η 204699 (last X * X 4 * (last X)⁻¹ * (X 5)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c38
  · change Bound (state Z) η 1451
      (cycle X * cycle X * cycle X * (still (X 10))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=1026) (b:=1026) (c:=0) p (by decide) ?_ ?_ ?_
    · change Bound Z η 1026 (X 3 * X 3 * last X * (X 10)⁻¹) 1
      simpa only [last,mul_assoc] using h.c36
    · change Bound Z η 1026 (X 3 * last X * X 3 * (X 10)⁻¹) 1
      simpa only [last,mul_assoc,inv_mul_cancel_left] using h.c2
    · change Bound Z η 0 (last X * X 3 * X 3 * (X 10)⁻¹) 1
      rw [show last X * X 3 * X 3 * (X 10)⁻¹ = 1 by unfold last; group]
      exact (Bound.same _ _ _).weaken (by decide) p
  · change Bound (state Z) η 291990
      (still (X 10) * still (X 17) * (still (X 10))⁻¹ * (still (X 17))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=168580) (by decide) p h.c3
  · change Bound (state Z) η 3828
      (still (X 1) * still (X 5) * (still (X 1))⁻¹ * (still (X 6))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=2210) (by decide) p h.c4
  · change Bound (state Z) η 17241
      (still (X 1) * still (X 2) * (still (X 1))⁻¹ * (still (X 7))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=9954) (by decide) p h.c5
  · change Bound (state Z) η 648234
      (still (X 17) * still (X 17) * still (X 17) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=374258) (by decide) p h.c6
  · change Bound (state Z) η 1778
      (still (X 0) * still (X 0) * still (X 0) * (still (X 18))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c7
  · change Bound (state Z) η 545723
      (still (X 18) * still (X 18) * still (X 17) * (still (X 1))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=315073) (by decide) p h.c8
  · change Bound (state Z) η 1028536
      (still (X 1) * still (X 1) * still (X 1)) 1
    rw [still_mul,still_mul]
    exact stillOne (a:=593825) (by decide) p h.c9
  · change Bound (state Z) η 112802
      (still (X 1) * still (X 4) * (still (X 1))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=65126) (by decide) p h.c10
  · change Bound (state Z) η 30369
      (still (X 5) * still (X 6) * (still (X 5))⁻¹ * (still (X 6))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=17533) (by decide) p h.c11
  · change Bound (state Z) η 1778
      (still (X 4) * still (X 0) * (still (X 4))⁻¹ * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c12
  · change Bound (state Z) η 1365652
      ((still (X 11))⁻¹ * still (X 0) * still (X 11) * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=788459) (by decide) p h.c13
  · change Bound (state Z) η 5162369
      (still (X 11) * still (X 4) * (still (X 11))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=2980495) (by decide) p h.c14
  · change Bound (state Z) η 1778
      (still (X 7) * still (X 2) * (still (X 7))⁻¹ * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c15
  · change Bound (state Z) η 20579
      ((still (X 8))⁻¹ * still (X 2) * still (X 8) * (still (X 2))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=11881) (by decide) p h.c16
  · change Bound (state Z) η 1778
      (still (X 1) * still (X 8) * (still (X 1))⁻¹ * (still (X 9))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c17
  · change Bound (state Z) η 210001
      (still (X 9) * still (X 8) * (still (X 9))⁻¹ * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=121244) (by decide) p h.c18
  · change Bound (state Z) η 3439
      (still (X 7) * still (X 8) * (still (X 7))⁻¹ * (still (X 8))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1985) (by decide) p h.c19
  · change Bound (state Z) η 217541
      (still (X 2) * still (X 0) * (still (X 2))⁻¹ * (still (X 0))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=125597) (by decide) p h.c20
  · change Bound (state Z) η 478454
      (still (X 2) * still (X 4) * (still (X 2))⁻¹ * (still (X 4))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=276235) (by decide) p h.c21
  · change Bound (state Z) η 4788
      (still (X 2) * still (X 5) * (still (X 2))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=2764) (by decide) p h.c22
  · change Bound (state Z) η 3014
      (still (X 7) * still (X 5) * (still (X 7))⁻¹ * (still (X 5))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1740) (by decide) p h.c23
  · change Bound (state Z) η 1778
      (still (X 2) * still (X 6) * (still (X 2))⁻¹ * (still (X 15))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c24
  · change Bound (state Z) η 1913498
      ((cycle X)⁻¹ * still (X 11) * cycle X * (still (X 12))⁻¹) 1
    simp only [cycle,still,pulse_inv,pulse_mul]
    refine threeOne (a:=1825016) (b:=406687) (c:=406687) p (by decide) ?_ ?_ ?_
    · change Bound Z η 1825016 ((last X)⁻¹ * X 11 * last X * (X 12)⁻¹) 1
      simpa only [last,mul_inv_rev,inv_inv,mul_assoc] using h.c39
    · exact h.c25
    · exact h.c25
  · change Bound (state Z) η 1778
      (still (X 6) * still (X 4) * (still (X 23))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c26
  · change Bound (state Z) η 999340
      (still (X 4) * still (X 6) * (still (X 23))⁻¹ * (still (X 13))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=576969) (by decide) p h.c27
  · change Bound (state Z) η 1778
      (still (X 13) * still (X 12) * (still (X 22))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c28
  · change Bound (state Z) η 924417
      (still (X 12) * still (X 13) * (still (X 22))⁻¹ * (still (X 15))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=533712) (by decide) p h.c29
  · change Bound (state Z) η 1778
      (still (X 2) * still (X 10) * (still (X 2))⁻¹ * (still (X 14))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c30
  · change Bound (state Z) η 1778
      (still (X 6) * still (X 14) * (still (X 6))⁻¹ * (still (X 16))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c31
  · change Bound (state Z) η 43286
      (still (X 16) * still (X 14) * (still (X 16))⁻¹ * (still (X 14))⁻¹) (-1)
    simp only [still_inv,still_mul]
    exact stillNeg (a:=24991) (by decide) p h.c32
  · change Bound (state Z) η 1778
      ((still (X 11))⁻¹ * still (X 0) * (still (X 19))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1026) (by decide) p h.c33
  · change Bound (state Z) η 7744
      ((still (X 8))⁻¹ * still (X 2) * (still (X 20))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=4471) (by decide) p h.c34
  · change Bound (state Z) η 2820
      (still (X 7) * still (X 8) * (still (X 21))⁻¹) 1
    simp only [still_inv,still_mul]
    exact stillOne (a:=1628) (by decide) p h.c35

#print axioms trip
end
end MIPStar.Connes.Phase3Gap.EstuaryFlags

import Connes.Phase3Gap.Spin
import Connes.Phase3Gap.Quiet
import Connes.Phase3Gap.RawRoot
import Connes.Phase3Gap.Panels

/-! The signed and muted reductions are calculated at the initial
costs. Only their conclusions pass through the common sector. -/
namespace MIPStar.Connes.Phase3Gap.Combine
open Square Crest BlockBias BlockBias.Saber
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z S : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem lamp (X : Fin 20 → U d) (i : Fin 20) :
    lampFree X i = link (X i) (Quiet.muted X i) := by
  unfold Quiet.muted lampFree
  split <;> rfl

theorem pair (X : Fin 20 → U d) (i : Fin 48) :
    restore (lampFree X) i = link (restore X i) (restore (Quiet.muted X) i) := by
  fin_cases i <;> simp only [restore,lamp,link_mul,link_inv]

theorem positive {a : ℕ} {x y : U d} (h : size S = 1)
    (t : Bound S η a x 1) (u : Bound S η a y 1) :
    Bound (echo S) η a (link x y) 1 := by
  have e := echo_vec h t u
  rwa [link_one] at e

theorem negative {a : ℕ} {x y : U d} (h : size S = 1)
    (t : Bound S η a x (-1)) (u : Bound S η a y 1) :
    Bound (echo S) η a (link x y) (-1) := by
  have e := echo_vec h t u
  rwa [link_sign] at e

def tariff (a : ℕ) := ExactSector.bump (a+(a+2*996))

variable {G : Type} [Group G]
structure Combined (R : ℕ → G → G → Prop) (X : Fin 48 → G) (j : G) : Prop where
  c0 : R 479060 ((X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1
  c1 : R 456681 ((X 27) * (X 24) * (X 27)⁻¹ * (X 28)⁻¹) 1
  c2 : R 1157451 ((X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1
  c3 : R 1145159 ((X 27) * (X 28) * (X 27)⁻¹ * (X 29)⁻¹) 1
  c4 : R 2829 ((X 3) * (X 10) * (X 27)⁻¹ * (X 10)⁻¹) 1
  c5 : R 2829 ((X 27) * (X 34) * (X 3)⁻¹ * (X 34)⁻¹) 1
  c6 : R 226473 ((X 10) * (X 41) * (X 10)⁻¹ * (X 17)⁻¹) 1
  c7 : R 226638 ((X 34) * (X 17) * (X 34)⁻¹ * (X 41)⁻¹) 1
  c8 : R 14686 ((X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1
  c9 : R 14686 ((X 25) * (X 29) * (X 25)⁻¹ * (X 30)⁻¹) 1
  c10 : R 101437 ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c11 : R 101437 ((X 25) * (X 26) * (X 25)⁻¹ * (X 31)⁻¹) 1
  c12 : R 915537 ((X 17) * (X 17) * (X 17) * (X 0)⁻¹) 1
  c13 : R 915537 ((X 41) * (X 41) * (X 41) * (X 24)⁻¹) 1
  c14 : R 2829 ((X 0) * (X 0) * (X 0) * (X 18)⁻¹) 1
  c15 : R 2829 ((X 24) * (X 24) * (X 24) * (X 42)⁻¹) 1
  c16 : R 484431 ((X 18) * (X 18) * (X 17) * (X 1)⁻¹) 1
  c17 : R 484431 ((X 42) * (X 42) * (X 41) * (X 25)⁻¹) 1
  c18 : R 2088045 ((X 1) * (X 1) * (X 1)) 1
  c19 : R 2088045 ((X 25) * (X 25) * (X 25)) 1
  c20 : R 225303 ((X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1
  c21 : R 225303 ((X 25) * (X 28) * (X 25)⁻¹ * (X 28)⁻¹) 1
  c22 : R 135985 ((X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1
  c23 : R 135985 ((X 29) * (X 30) * (X 29)⁻¹ * (X 30)⁻¹) 1
  c24 : R 2829 ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c25 : R 2829 ((X 28) * (X 24) * (X 28)⁻¹ * (X 43)⁻¹) 1
  c26 : R 2203182 ((X 11)⁻¹ * (X 0) * (X 11) * (X 0)⁻¹) 1
  c27 : R 2203182 ((X 35)⁻¹ * (X 24) * (X 35) * (X 24)⁻¹) 1
  c28 : R 8203579 ((X 11) * (X 4) * (X 11)⁻¹ * (X 4)⁻¹) 1
  c29 : R 8203579 ((X 35) * (X 28) * (X 35)⁻¹ * (X 28)⁻¹) 1
  c30 : R 2829 ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c31 : R 2829 ((X 31) * (X 26) * (X 31)⁻¹ * (X 44)⁻¹) 1
  c32 : R 92829 ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c33 : R 92829 ((X 32)⁻¹ * (X 26) * (X 32) * (X 26)⁻¹) 1
  c34 : R 2829 ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c35 : R 2829 ((X 25) * (X 32) * (X 25)⁻¹ * (X 33)⁻¹) 1
  c36 : R 1119159 ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c37 : R 1119159 ((X 33) * (X 32) * (X 33)⁻¹ * (X 45)⁻¹) 1
  c38 : R 4567 ((X 7) * (X 8) * (X 7)⁻¹ * (X 8)⁻¹) 1
  c39 : R 4567 ((X 31) * (X 32) * (X 31)⁻¹ * (X 32)⁻¹) 1
  c40 : R 368615 ((X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1
  c41 : R 368615 ((X 26) * (X 24) * (X 26)⁻¹ * (X 24)⁻¹) 1
  c42 : R 911152 ((X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1
  c43 : R 911152 ((X 26) * (X 28) * (X 26)⁻¹ * (X 28)⁻¹) 1
  c44 : R 25606 ((X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1
  c45 : R 25606 ((X 26) * (X 29) * (X 26)⁻¹ * (X 29)⁻¹) 1
  c46 : R 4431 ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c47 : R 4431 ((X 31) * (X 29) * (X 31)⁻¹ * (X 29)⁻¹) 1
  c48 : R 2829 ((X 2) * (X 6) * (X 2)⁻¹ * (X 15)⁻¹) 1
  c49 : R 2829 ((X 26) * (X 30) * (X 26)⁻¹ * (X 39)⁻¹) 1
  c50 : R 1123291 ((X 3)⁻¹ * (X 11) * (X 3) * (X 12)⁻¹) 1
  c51 : R 1034138 ((X 27)⁻¹ * (X 35) * (X 27) * (X 36)⁻¹) 1
  c52 : R 2829 ((X 6) * (X 4) * (X 23)⁻¹) 1
  c53 : R 2829 ((X 30) * (X 28) * (X 47)⁻¹) 1
  c54 : R 1924029 ((X 4) * (X 6) * (X 23)⁻¹ * (X 13)⁻¹) 1
  c55 : R 1924029 ((X 28) * (X 30) * (X 47)⁻¹ * (X 37)⁻¹) 1
  c56 : R 2829 ((X 13) * (X 12) * (X 22)⁻¹) 1
  c57 : R 2829 ((X 37) * (X 36) * (X 46)⁻¹) 1
  c58 : R 1645533 ((X 12) * (X 13) * (X 22)⁻¹ * (X 15)⁻¹) 1
  c59 : R 1645533 ((X 36) * (X 37) * (X 46)⁻¹ * (X 39)⁻¹) 1
  c60 : R 2829 ((X 2) * (X 10) * (X 26)⁻¹ * (X 14)⁻¹) 1
  c61 : R 2829 ((X 26) * (X 34) * (X 2)⁻¹ * (X 38)⁻¹) 1
  c62 : R 2829 ((X 6) * (X 14) * (X 30)⁻¹ * (X 16)⁻¹) 1
  c63 : R 2829 ((X 30) * (X 38) * (X 6)⁻¹ * (X 40)⁻¹) 1
  c64 : R 145789 ((X 16) * (X 38) * (X 40)⁻¹ * (X 14)⁻¹) j
  c65 : R 158484 ((X 40) * (X 14) * (X 16)⁻¹ * (X 38)⁻¹) j
  c66 : R 2829 ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c67 : R 2829 ((X 35)⁻¹ * (X 24) * (X 43)⁻¹) 1
  c68 : R 28190 ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c69 : R 28190 ((X 32)⁻¹ * (X 26) * (X 44)⁻¹) 1
  c70 : R 3976 ((X 7) * (X 8) * (X 21)⁻¹) 1
  c71 : R 3976 ((X 31) * (X 32) * (X 45)⁻¹) 1
  c72 : R 2829 ((X 3) * (X 3) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 10)⁻¹) 1
  c73 : R 2829 ((X 27) * (X 27) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 34)⁻¹) 1
  c74 : R 1260219 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 24) * (X 27) * (X 27) * (X 10)⁻¹ * (X 4)⁻¹) 1
  c75 : R 1228843 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 0) * (X 3) * (X 3) * (X 34)⁻¹ * (X 28)⁻¹) 1
  c76 : R 572746 ((X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 28) * (X 27) * (X 27) * (X 10)⁻¹ * (X 5)⁻¹) 1
  c77 : R 522524 ((X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 4) * (X 3) * (X 3) * (X 34)⁻¹ * (X 29)⁻¹) 1
  c78 : R 5834744 ((X 3) * (X 3) * (X 34)⁻¹ * (X 35) * (X 34) * (X 3)⁻¹ * (X 3)⁻¹ * (X 12)⁻¹) 1
  c79 : R 5695765 ((X 27) * (X 27) * (X 10)⁻¹ * (X 11) * (X 10) * (X 27)⁻¹ * (X 27)⁻¹ * (X 36)⁻¹) 1

theorem merge (m : ∀ i, Moves Z η (RushSaber.fee i) (X i) (Y i)) (p : 0 ≤ η)
    (h : RushSaber.Inputs (Bound Z η) X (-1)) (t : size S = 1)
    (a : ∀ {b : ℕ} (x y : U d), Bound Z η b x y → Bound S η (tariff b) x y)
    (z : Spin.Inputs (Bound (echo S) η) (lampFree X) (-1)) :
    Combined (Bound (echo S) η) (restore (lampFree X)) (-1) := by
  obtain ⟨f,g⟩ := Quiet.both m p h
  have b := RawRoot.cube m p h
  constructor
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c0) (a _ _ g.c0)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c1) (a _ _ g.c1)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c2) (a _ _ g.c2)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c3) (a _ _ g.c3)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c4) (a _ _ g.c4)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c5) (a _ _ g.c5)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c6) (a _ _ g.c6)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c7) (a _ _ g.c7)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c8) (a _ _ g.c8)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c9) (a _ _ g.c9)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c10) (a _ _ g.c10)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c11) (a _ _ g.c11)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ b) (a _ _ b)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ b) (a _ _ b)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c14) (a _ _ g.c14)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c15) (a _ _ g.c15)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c16) (a _ _ g.c16)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c17) (a _ _ g.c17)
  · exact z.c10
  · exact z.c10
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c20) (a _ _ g.c20)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c21) (a _ _ g.c21)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c22) (a _ _ g.c22)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c23) (a _ _ g.c23)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c24) (a _ _ g.c24)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c25) (a _ _ g.c25)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c26) (a _ _ g.c26)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c27) (a _ _ g.c27)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c28) (a _ _ g.c28)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c29) (a _ _ g.c29)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c30) (a _ _ g.c30)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c31) (a _ _ g.c31)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c32) (a _ _ g.c32)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c33) (a _ _ g.c33)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c34) (a _ _ g.c34)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c35) (a _ _ g.c35)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c36) (a _ _ g.c36)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c37) (a _ _ g.c37)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c38) (a _ _ g.c38)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c39) (a _ _ g.c39)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c40) (a _ _ g.c40)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c41) (a _ _ g.c41)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c42) (a _ _ g.c42)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c43) (a _ _ g.c43)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c44) (a _ _ g.c44)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c45) (a _ _ g.c45)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c46) (a _ _ g.c46)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c47) (a _ _ g.c47)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c48) (a _ _ g.c48)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c49) (a _ _ g.c49)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c50) (a _ _ g.c50)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c51) (a _ _ g.c51)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c52) (a _ _ g.c52)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c53) (a _ _ g.c53)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c54) (a _ _ g.c54)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c55) (a _ _ g.c55)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c56) (a _ _ g.c56)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c57) (a _ _ g.c57)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c58) (a _ _ g.c58)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c59) (a _ _ g.c59)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c60) (a _ _ g.c60)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c61) (a _ _ g.c61)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c62) (a _ _ g.c62)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c63) (a _ _ g.c63)
  · simp only [pair,link_mul,link_inv]
    exact negative t (a _ _ f.c64) (a _ _ g.c64)
  · simp only [pair,link_mul,link_inv]
    exact negative t (a _ _ f.c65) (a _ _ g.c65)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c66) (a _ _ g.c66)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c67) (a _ _ g.c67)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c68) (a _ _ g.c68)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c69) (a _ _ g.c69)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c70) (a _ _ g.c70)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c71) (a _ _ g.c71)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c72) (a _ _ g.c72)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c73) (a _ _ g.c73)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c74) (a _ _ g.c74)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c75) (a _ _ g.c75)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c76) (a _ _ g.c76)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c77) (a _ _ g.c77)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c78) (a _ _ g.c78)
  · simp only [pair,link_mul,link_inv]
    exact positive t (a _ _ f.c79) (a _ _ g.c79)

theorem bounds
    (h : Combined (Bound Z η) (restore X) (-1)) (p : 0 ≤ η) :
    Panels.Large (Bound Z (((180000:ℕ):ℝ)*η)) (restore X) (-1) ∧
    Chord.Pair (Bound Z (((44000:ℕ):ℝ)*η) 48) (restore X) (-1) := by
  rw [← Fare.rescale,← Fare.rescale]
  constructor
  · constructor
    · exact h.c0.weaken (by decide) p
    · exact h.c1.weaken (by decide) p
    · exact h.c2.weaken (by decide) p
    · exact h.c3.weaken (by decide) p
    · exact h.c4.weaken (by decide) p
    · exact h.c5.weaken (by decide) p
    · exact h.c6.weaken (by decide) p
    · exact h.c7.weaken (by decide) p
    · exact h.c8.weaken (by decide) p
    · exact h.c9.weaken (by decide) p
    · exact h.c10.weaken (by decide) p
    · exact h.c11.weaken (by decide) p
    · exact h.c12.weaken (by decide) p
    · exact h.c13.weaken (by decide) p
    · exact h.c14.weaken (by decide) p
    · exact h.c15.weaken (by decide) p
    · exact h.c16.weaken (by decide) p
    · exact h.c17.weaken (by decide) p
    · exact h.c18.weaken (by decide) p
    · exact h.c19.weaken (by decide) p
    · exact h.c20.weaken (by decide) p
    · exact h.c21.weaken (by decide) p
    · exact h.c22.weaken (by decide) p
    · exact h.c23.weaken (by decide) p
    · exact h.c24.weaken (by decide) p
    · exact h.c25.weaken (by decide) p
    · exact h.c26.weaken (by decide) p
    · exact h.c27.weaken (by decide) p
    · exact h.c28.weaken (by decide) p
    · exact h.c29.weaken (by decide) p
    · exact h.c30.weaken (by decide) p
    · exact h.c31.weaken (by decide) p
    · exact h.c32.weaken (by decide) p
    · exact h.c33.weaken (by decide) p
    · exact h.c34.weaken (by decide) p
    · exact h.c35.weaken (by decide) p
    · exact h.c36.weaken (by decide) p
    · exact h.c37.weaken (by decide) p
    · exact h.c38.weaken (by decide) p
    · exact h.c39.weaken (by decide) p
    · exact h.c40.weaken (by decide) p
    · exact h.c41.weaken (by decide) p
    · exact h.c42.weaken (by decide) p
    · exact h.c43.weaken (by decide) p
    · exact h.c44.weaken (by decide) p
    · exact h.c45.weaken (by decide) p
    · exact h.c46.weaken (by decide) p
    · exact h.c47.weaken (by decide) p
    · exact h.c48.weaken (by decide) p
    · exact h.c49.weaken (by decide) p
    · exact h.c50.weaken (by decide) p
    · exact h.c51.weaken (by decide) p
    · exact h.c52.weaken (by decide) p
    · exact h.c53.weaken (by decide) p
    · exact h.c54.weaken (by decide) p
    · exact h.c55.weaken (by decide) p
    · exact h.c56.weaken (by decide) p
    · exact h.c57.weaken (by decide) p
    · exact h.c58.weaken (by decide) p
    · exact h.c59.weaken (by decide) p
    · exact h.c60.weaken (by decide) p
    · exact h.c61.weaken (by decide) p
    · exact h.c62.weaken (by decide) p
    · exact h.c63.weaken (by decide) p
    · exact h.c64.weaken (by decide) p
    · exact h.c65.weaken (by decide) p
    · exact h.c66.weaken (by decide) p
    · exact h.c67.weaken (by decide) p
    · exact h.c68.weaken (by decide) p
    · exact h.c69.weaken (by decide) p
    · exact h.c70.weaken (by decide) p
    · exact h.c71.weaken (by decide) p
    · exact h.c72.weaken (by decide) p
    · exact h.c73.weaken (by decide) p
    · exact h.c74.weaken (by decide) p
    · exact h.c75.weaken (by decide) p
    · exact h.c76.weaken (by decide) p
    · exact h.c77.weaken (by decide) p
    · exact h.c78.weaken (by decide) p
    · exact h.c79.weaken (by decide) p
  · constructor
    · exact h.c10.weaken (by decide) p
    · exact h.c11.weaken (by decide) p
    · exact h.c18.weaken (by decide) p
    · exact h.c19.weaken (by decide) p
    · exact h.c24.weaken (by decide) p
    · exact h.c25.weaken (by decide) p
    · exact h.c30.weaken (by decide) p
    · exact h.c31.weaken (by decide) p
    · exact h.c32.weaken (by decide) p
    · exact h.c33.weaken (by decide) p
    · exact h.c34.weaken (by decide) p
    · exact h.c35.weaken (by decide) p
    · exact h.c36.weaken (by decide) p
    · exact h.c37.weaken (by decide) p
    · exact h.c46.weaken (by decide) p
    · exact h.c47.weaken (by decide) p
    · exact h.c66.weaken (by decide) p
    · exact h.c67.weaken (by decide) p
    · exact h.c68.weaken (by decide) p
    · exact h.c69.weaken (by decide) p
    · exact h.c70.weaken (by decide) p
    · exact h.c71.weaken (by decide) p

#print axioms pair
#print axioms merge
#print axioms bounds
end
end MIPStar.Connes.Phase3Gap.Combine

import Connes.Phase3Gap.Sheet

/-! Use a separate price for the relations which the chord identities use.
The field subscripts agree with the original Arch and Crest structures. -/
namespace MIPStar.Connes.Phase3Gap.Chord
open Square Crest
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 16384

variable {G : Type} [Group G]

structure Pair (R : G → G → Prop) (X : Fin 48 → G) (j : G) : Prop where
  c10 : R ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c11 : R ((X 25) * (X 26) * (X 25)⁻¹ * (X 31)⁻¹) 1
  c18 : R ((X 1) * (X 1) * (X 1)) 1
  c19 : R ((X 25) * (X 25) * (X 25)) 1
  c24 : R ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c25 : R ((X 28) * (X 24) * (X 28)⁻¹ * (X 43)⁻¹) 1
  c30 : R ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c31 : R ((X 31) * (X 26) * (X 31)⁻¹ * (X 44)⁻¹) 1
  c32 : R ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c33 : R ((X 32)⁻¹ * (X 26) * (X 32) * (X 26)⁻¹) 1
  c34 : R ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c35 : R ((X 25) * (X 32) * (X 25)⁻¹ * (X 33)⁻¹) 1
  c36 : R ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c37 : R ((X 33) * (X 32) * (X 33)⁻¹ * (X 45)⁻¹) 1
  c46 : R ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c47 : R ((X 31) * (X 29) * (X 31)⁻¹ * (X 29)⁻¹) 1
  c66 : R ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c67 : R ((X 35)⁻¹ * (X 24) * (X 43)⁻¹) 1
  c68 : R ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c69 : R ((X 32)⁻¹ * (X 26) * (X 44)⁻¹) 1
  c70 : R ((X 7) * (X 8) * (X 21)⁻¹) 1
  c71 : R ((X 31) * (X 32) * (X 45)⁻¹) 1

structure Single (R : G → G → Prop) (X : Fin 24 → G) (j : G) : Prop where
  c5 : R ((X 1) * (X 2) * (X 1)⁻¹ * (X 7)⁻¹) 1
  c9 : R ((X 1) * (X 1) * (X 1)) 1
  c12 : R ((X 4) * (X 0) * (X 4)⁻¹ * (X 19)⁻¹) 1
  c15 : R ((X 7) * (X 2) * (X 7)⁻¹ * (X 20)⁻¹) 1
  c16 : R ((X 8)⁻¹ * (X 2) * (X 8) * (X 2)⁻¹) 1
  c17 : R ((X 1) * (X 8) * (X 1)⁻¹ * (X 9)⁻¹) 1
  c18 : R ((X 9) * (X 8) * (X 9)⁻¹ * (X 21)⁻¹) 1
  c23 : R ((X 7) * (X 5) * (X 7)⁻¹ * (X 5)⁻¹) 1
  c33 : R ((X 11)⁻¹ * (X 0) * (X 19)⁻¹) 1
  c34 : R ((X 8)⁻¹ * (X 2) * (X 20)⁻¹) 1
  c35 : R ((X 7) * (X 8) * (X 21)⁻¹) 1

variable {d k : ℕ} {η : ℝ} {Z : Rect d k}

section
open Arch

end

section
open Narrow

end

variable {X : Fin 24 → U d} {Y : Fin 24 → U k}
  (m : ∀ i, Moves Z η 1 (X i) (Y i)) (h : Single (Bound Z η 48) X (-1))

include h

theorem qp : Bound Z η 96 (X 9 * X 8 * (X 8 * X 9)⁻¹ * (X 7)⁻¹) 1 := by
  have e := h.c18.prod h.c35.flip
  convert e using 1
  group

include m

theorem shear : Bound Z η 98 (X 2 * X 7 * (X 7 * X 2)⁻¹ * (X 8)⁻¹) 1 :=
  triangle h.c34 h.c15 (m 8)

theorem rot : Bound Z η 50 (X 1 * X 2 * (X 1)⁻¹) (X 7) := h.c5.strip (m 7)

theorem central_e : Bound Z η 166
    (X 2 * ((X 1)⁻¹ * X 5 * X 1) * (X 2)⁻¹ * ((X 1)⁻¹ * X 5 * X 1)⁻¹) 1 := by
  have u := rot m h
  have t := ((m 1).mul (m 2)).mul (m 1).inv
  have w := ((((u.right (m 5)).mul (u.inv t) t.inv).right (m 5).inv).trans h.c23)
  have e := w.conjugate (m 1).inv
  convert e using 1
  group

theorem other : Bound Z η 162 (X 1 * X 7 * (X 1)⁻¹) ((X 1)⁻¹ * X 2 * X 1) := by
  have f := m 1
  have w : Bound Z η 50 (X 1 * X 1) (X 1)⁻¹ := by
    have e := h.c9.right f.inv
    rwa [mul_inv_cancel_right,one_mul] at e
  have g := ((rot m h).symm.left (X 1)).right f.inv
  have v := (w.right (m 2)).mul (w.inv (f.mul f)) (f.mul f).inv
  rw [inv_inv] at v
  apply Bound.trans (j := 110) g
  convert v using 1
  group

/-- Rotation transports the first commutator to the second. -/
theorem second : Bound Z η 596
    (X 7 * ((X 1)⁻¹ * X 2 * X 1) * ((X 1)⁻¹ * X 2 * X 1 * X 7)⁻¹ * (X 9)⁻¹) 1 := by
  have u := (rot m h).symm
  have v := (other m h).symm
  have f := ((m 1).inv.mul (m 2)).mul (m 1)
  have a := (u.mul v f).mul (u.inv (m 7)) (m 7).inv
  have b := (a.mul (v.inv f) f.inv).right (m 9).inv
  have c := ((shear m h).conjugate (m 1)).prod h.c17
  rw [mul_inv_rev (_ * _ * _) (X 7), ← mul_assoc]
  apply Bound.trans (j := 148) b
  convert c using 1
  group

#print axioms second
#print axioms central_e

end
end MIPStar.Connes.Phase3Gap.Chord

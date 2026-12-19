import Connes.Phase3Gap.EstuaryTriple
import Connes.Phase3Gap.Estuary

/-! Use the separate prices on the second shear. The rotation
itself is inexpensive to move, but its order test is costly. -/
namespace MIPStar.Connes.Phase3Gap.Estuary
open Square Crest
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k} {a b n t : U d} {y : U k}
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem triangle {u v w : ℕ} (p : Bound Z η u (n⁻¹*a*t⁻¹) 1)
    (q : Bound Z η v (b*a*b⁻¹*t⁻¹) 1) (mn : Moves Z η w n y) :
    Bound Z η (v+u+2*w) (a*b*(b*a)⁻¹*n⁻¹) 1 := by
  have g := (p.prod q.flip).conjugate mn
  rwa [show n*(n⁻¹*a*t⁻¹*(b*a*b⁻¹*t⁻¹)⁻¹)*n⁻¹ = a*b*(b*a)⁻¹*n⁻¹ by group] at g

theorem switch {u w : ℕ} (p : Bound Z η u (n⁻¹*a*n*a⁻¹) 1)
    (mn : Moves Z η w n y) : Bound Z η (u+2*w) (a*n*a⁻¹*n⁻¹) 1 := by
  have h := p.conjugate mn
  rwa [show n*(n⁻¹*a*n*a⁻¹)*n⁻¹ = a*n*a⁻¹*n⁻¹ by group] at h

variable {X : Fin 24 → U d} {Y : Fin 24 → U k}
  (m : ∀ i, Moves Z η (three i) (X i) (Y i)) (h : EstuaryFlags.Full (Bound Z η) X (-1))

include h

theorem qp : Bound Z η 212821 (X 9 * X 8 * (X 8 * X 9)⁻¹ * (X 7)⁻¹) 1 := by
  have e := h.c18.prod h.c35.flip
  convert e using 1
  group

include m

theorem shear : Bound Z η 452574 (X 2 * X 7 * (X 7 * X 2)⁻¹ * (X 8)⁻¹) 1 :=
  triangle h.c34 h.c15 (m 8)

theorem rot : Bound Z η 388139 (X 1 * X 2 * (X 1)⁻¹) (X 7) := h.c5.strip (m 7)

theorem central_e : Bound Z η 4709422
    (X 2 * ((X 1)⁻¹ * X 5 * X 1) * (X 2)⁻¹ * ((X 1)⁻¹ * X 5 * X 1)⁻¹) 1 := by
  have u := rot m h
  have t := ((m 1).mul (m 2)).mul (m 1).inv
  have w := ((((u.right (m 5)).mul (u.inv t) t.inv).right (m 5).inv).trans h.c23)
  have e := w.conjugate (m 1).inv
  convert e using 1
  group

theorem other : Bound Z η 2865151 (X 1 * X 7 * (X 1)⁻¹) ((X 1)⁻¹ * X 2 * X 1) := by
  have f := m 1
  have w : Bound Z η 1029726 (X 1 * X 1) (X 1)⁻¹ := by
    have e := h.c9.right f.inv
    rwa [mul_inv_cancel_right,one_mul] at e
  have g := ((rot m h).symm.left (X 1)).right f.inv
  have v := (w.right (m 2)).mul (w.inv (f.mul f)) (f.mul f).inv
  rw [inv_inv] at v
  apply Bound.trans (j := 2475822) g
  convert v using 1
  group

/-- Rotation transports the first commutator to the second. -/
theorem second : Bound Z η 9391310
    (X 7 * ((X 1)⁻¹ * X 2 * X 1) * ((X 1)⁻¹ * X 2 * X 1 * X 7)⁻¹ * (X 9)⁻¹) 1 := by
  have u := (rot m h).symm
  have v := (other m h).symm
  have f := ((m 1).inv.mul (m 2)).mul (m 1)
  have a := (u.mul v f).mul (u.inv (m 7)) (m 7).inv
  have b := (a.mul (v.inv f) f.inv).right (m 9).inv
  have c := ((shear m h).conjugate (m 1)).prod h.c17
  rw [mul_inv_rev (_ * _ * _) (X 7), ← mul_assoc]
  apply Bound.trans (j := 455542) b
  convert c using 1
  group

theorem na :
    Bound Z η 1913282 (X 11 * X 0 * (X 11)⁻¹ * (X 0)⁻¹) 1 := by
  have e := (switch h.c13 (m 11)).flip
  convert e using 1
  group

#print axioms central_e
#print axioms second
#print axioms na
end
end MIPStar.Connes.Phase3Gap.Estuary

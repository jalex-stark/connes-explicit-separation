import Connes.CrestCyclic

/-! In the two boards the cyclic relations already involve the common
root. Use those relations before making the 48-letter substitution.
The lifted walk will only need the four conclusions, never the root. -/
namespace MIPStar.Connes.Phase3Gap.Cyclic
open Square Crest
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 1600000

structure Basic (R : U d → U d → Prop) (X : Fin 20 → U d) : Prop where
  lamp : R (X 9 * X 16 * (X 9)⁻¹ * (X 16)⁻¹) 1
  third : R (X 16 * X 16 * X 16 * (X 0)⁻¹) 1
  ninth : R (X 0 * X 0 * X 0 * (X 17)⁻¹) 1
  total : R (X 17 * X 16 * X 17 * (X 1)⁻¹) 1
  law : R (X 1 * X 1 * X 1) 1

structure Core (R : U d → U d → Prop) (z a r i : U d) : Prop where
  lamp_a : R (z*a*z⁻¹*a⁻¹) 1
  lamp_r : R (z*r*z⁻¹*r⁻¹) 1
  rot : R (r*a*r⁻¹*a⁻¹) 1
  ord : R (i*i*(i*i)*(i*i)*a) 1

theorem central {a z : U d} {x : U k}
    (h : Bound Z η 50 (z*a*z⁻¹*a⁻¹) 1) (m : Moves Z η 1 a x) (n : ℕ) :
    Bound Z η (n*52) (z*a^n*z⁻¹*(a^n)⁻¹) 1 := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,mul_inv_cancel,inv_one,mul_one,zero_mul]
    exact Bound.same _ _ _
  | succ n ih =>
    have w := h.prod (ih.conjugate m)
    rw [pow_succ',show (n+1)*52 = n*52+2*1+50 by omega]
    rw [show z*(a*a^n)*z⁻¹*(a*a^n)⁻¹ =
      z*a*z⁻¹*a⁻¹*(a*(z*a^n*z⁻¹*(a^n)⁻¹)*a⁻¹) by group]
    exact w

variable (m : ∀ i, Moves Z η 1 (X i) (Y i))
  (h : Basic (Bound Z η 48) X) (p : 0 ≤ η)
include m h

theorem third : Bound Z η 50 (X 0) (X 16 ^ 3) := by
  rw [pow_succ,pow_two]
  exact (h.third.strip (m 0)).symm

theorem cubic : Bound Z η 154 (X 0*X 0*X 0) (X 16 ^ 9) := by
  have u := third m h
  rw [show X 16 ^ 9 = X 16 ^ 3 * X 16 ^ 3 * X 16 ^ 3 by group]
  exact (u.mul u (m 0)).mul u (m 0)

theorem ninth : Bound Z η 204 (X 17) (X 16 ^ 9) :=
  (h.ninth.strip (m 17)).symm.trans (cubic m h)

theorem turn : Bound Z η 462 (X 1) (X 16 ^ 19) := by
  have u := ninth m h
  rw [show X 16 ^ 19 = X 16 ^ 9 * X 16 * X 16 ^ 9 by group]
  exact (h.total.strip (m 1)).symm.trans ((u.right (m 16)).mul u (m 17))

theorem order :
    let i := X 0*X 0*X 0
    Bound Z η 2456 (i*i*(i*i)*(i*i)*X 0) 1 := by
  have v := cubic m h
  have a := third m h
  have r := turn m h
  have b := ((m 0).mul (m 0)).mul (m 0)
  have e := v.mul v b
  have f := b.mul b
  have u := (((e.mul e f).mul e f).mul a (m 0))
  have w := (r.mul r (m 1)).mul r (m 1)
  rw [show X 16 ^ 9 * X 16 ^ 9 * (X 16 ^ 9 * X 16 ^ 9) *
    (X 16 ^ 9 * X 16 ^ 9) * X 16 ^ 3 = X 16 ^ 19 * X 16 ^ 19 * X 16 ^ 19 by group] at u
  exact (u.trans w.symm).trans h.law

theorem rotation : Bound Z η 1034 (X 1*X 0*(X 1)⁻¹*(X 0)⁻¹) 1 := by
  have r := turn m h
  have a := third m h
  have u := (((r.mul a (m 0)).mul (r.inv (m 1)) (m 1).inv).mul (a.inv (m 0)) (m 0).inv)
  rw [show X 16 ^ 19 * X 16 ^ 3 * (X 16 ^ 19)⁻¹ * (X 16 ^ 3)⁻¹ = 1 by group] at u
  exact u

include p in
theorem core {z : U d} {w : U k} (mz : Moves Z η 1 z w)
    (e : Bound Z η 50 (z*X 16*z⁻¹*(X 16)⁻¹) 1) :
    Core (Bound Z (64*η) 48) z (X 0) (X 1) (X 0*X 0*X 0) := by
  have price {a b : U d} {i : ℕ} (x : Bound Z η i a b) (q : i ≤ 3072) :
      Bound Z (64*η) 48 a b :=
    (AtVec.mono (x.weaken q p) (by push_cast; linarith only [p]))
  refine ⟨price (replace_right (third m h) (m 0) mz (central e (m 16) 3)) (by decide),
    price (replace_right (turn m h) (m 1) mz (central e (m 16) 19)) (by decide),
    price (rotation m h) (by decide),price (order m h) (by decide)⟩

include p in
theorem both :
    Core (Bound Z (64*η) 48) (X 9) (X 0) (X 1) (X 0*X 0*X 0) ∧
    Core (Bound Z (64*η) 48) (X 9)⁻¹ (X 0) (X 1) (X 0*X 0*X 0) := by
  refine ⟨core m h p (m 9) (h.lamp.weaken (by decide) p),core m h p (m 9).inv ?_⟩
  have u := (h.lamp.conjugate (m 9).inv).flip
  convert u using 1
  group

#print axioms both
end
end MIPStar.Connes.Phase3Gap.Cyclic

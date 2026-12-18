module

public import Connes.CrestProgram
public import Connes.CrestDelta

@[expose] public section
/-! CREST §2. The shared root at the vector level. No commutation
is transferred from a vector to all vectors in the representation. -/
namespace MIPStar.Connes.Crest

open Square
noncomputable section
variable {d k i j : ℕ} {η : ℝ} {Z : Rect d k} {a b z : U d} {x y : U k}

theorem central_power (h : Bound Z η 48 (z*a*z⁻¹*a⁻¹) 1)
    (m : Moves Z η 1 a x) (n : ℕ) :
    Bound Z η (n*50) (z*a^n*z⁻¹*(a^n)⁻¹) 1 := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,mul_inv_cancel,inv_one,mul_one,zero_mul]
    exact Bound.same _ _ _
  | succ n ih =>
    have w := h.prod (ih.conjugate m)
    rw [pow_succ',show (n+1)*50 = n*50+2*1+48 by omega]
    rw [show z*(a*a^n)*z⁻¹*(a*a^n)⁻¹ =
      z*a*z⁻¹*a⁻¹*(a*(z*a^n*z⁻¹*(a^n)⁻¹)*a⁻¹) by group]
    exact w

theorem replace_right (h : Bound Z η i a b) (ma : Moves Z η 1 a x) (mz : Moves Z η 1 z y)
    (q : Bound Z η j (z*b*z⁻¹*b⁻¹) 1) :
    Bound Z η (i+2+2+(i+2)+j) (z*a*z⁻¹*a⁻¹) 1 :=
  (((h.left z).right mz.inv).mul (h.inv ma) ma.inv).trans q

variable {X : Fin 24 → U d} {Y : Fin 24 → U k}
  (m : ∀ i, Moves Z η 1 (X i) (Y i)) (h : Scheme (Bound Z η 48) X (-1))

include m h

theorem power_a : Bound Z η 50 (X 0) (X 17 ^ 3) := by
  rw [pow_succ,pow_two]
  exact (h.c6.strip (m 0)).symm

theorem power_i : Bound Z η 204 (X 18) (X 17 ^ 9) := by
  have u := power_a m h
  rw [show X 17 ^ 9 = X 17 ^ 3 * X 17 ^ 3 * X 17 ^ 3 by group]
  exact (h.c7.strip (m 18)).symm.trans ((u.mul u (m 0)).mul u (m 0))

theorem power_r : Bound Z η 462 (X 1) (X 17 ^ 19) := by
  have u := power_i m h
  rw [show X 17 ^ 19 = X 17 ^ 9 * X 17 ^ 9 * X 17 by group]
  exact (h.c8.strip (m 1)).symm.trans ((u.mul u (m 18)).right (m 17))

theorem lamp_a : Bound Z η 256 (X 10 * X 0 * (X 10)⁻¹ * (X 0)⁻¹) 1 :=
  replace_right (power_a m h) (m 0) (m 10) (central_power h.c3 (m 17) 3)

theorem lamp_r : Bound Z η 1880 (X 10 * X 1 * (X 10)⁻¹ * (X 1)⁻¹) 1 :=
  replace_right (power_r m h) (m 1) (m 10) (central_power h.c3 (m 17) 19)

theorem rotation_a : Bound Z η 1034 (X 1 * X 0 * (X 1)⁻¹ * (X 0)⁻¹) 1 := by
  have r := power_r m h
  have a := power_a m h
  have u := (((r.mul a (m 0)).mul (r.inv (m 1)) (m 1).inv).mul (a.inv (m 0)) (m 0).inv)
  rw [show X 17 ^ 19 * X 17 ^ 3 * (X 17 ^ 19)⁻¹ * (X 17 ^ 3)⁻¹ = 1 by group] at u
  exact u

theorem order_a : Bound Z η 2728
    (X 18 * X 18 * (X 18 * X 18) * (X 18 * X 18) * X 0) 1 := by
  have r := power_r m h
  have a := power_a m h
  have v := power_i m h
  have e := v.mul v (m 18)
  have f := (m 18).mul (m 18)
  have u := (((e.mul e f).mul e f).mul a (m 0))
  have w := (r.mul r (m 1)).mul r (m 1)
  rw [show X 17 ^ 9 * X 17 ^ 9 * (X 17 ^ 9 * X 17 ^ 9) *
    (X 17 ^ 9 * X 17 ^ 9) * X 17 ^ 3 = X 17 ^ 19 * X 17 ^ 19 * X 17 ^ 19 by group] at u
  exact (u.trans w.symm).trans h.c9

#print axioms lamp_r
#print axioms order_a
#print axioms rotation_a

end
end MIPStar.Connes.Crest

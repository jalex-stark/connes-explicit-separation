import Connes.Phase3Gap.Chord

/-! Use just sixteen comparison units for the five original cyclic
relations. Conjugation still uses the full input price. -/
namespace MIPStar.Connes.Phase3Gap.Minor
open Square Crest Cyclic
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 1600000

section
theorem central {a z : U d} {x : U k}
    (h : Bound Z η 18 (z*a*z⁻¹*a⁻¹) 1) (m : Moves Z η 1 a x) (n : ℕ) :
    Bound Z η (n*20) (z*a^n*z⁻¹*(a^n)⁻¹) 1 := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,mul_inv_cancel,inv_one,mul_one,zero_mul]
    exact Bound.same _ _ _
  | succ n ih =>
    have w := h.prod (ih.conjugate m)
    rw [pow_succ',show (n+1)*20 = n*20+2*1+18 by omega]
    rw [show z*(a*a^n)*z⁻¹*(a*a^n)⁻¹ =
      z*a*z⁻¹*a⁻¹*(a*(z*a^n*z⁻¹*(a^n)⁻¹)*a⁻¹) by group]
    exact w

variable (m : ∀ i, Moves Z η 1 (X i) (Y i))
  (h : Basic (Bound Z η 16) X) (p : 0 ≤ η)
include m h

theorem third : Bound Z η 18 (X 0) (X 16 ^ 3) := by
  rw [pow_succ,pow_two]
  exact (h.third.strip (m 0)).symm

theorem cubic : Bound Z η 58 (X 0*X 0*X 0) (X 16 ^ 9) := by
  have u := third m h
  rw [show X 16 ^ 9 = X 16 ^ 3 * X 16 ^ 3 * X 16 ^ 3 by group]
  exact (u.mul u (m 0)).mul u (m 0)

theorem ninth : Bound Z η 76 (X 17) (X 16 ^ 9) :=
  (h.ninth.strip (m 17)).symm.trans (cubic m h)

theorem turn : Bound Z η 174 (X 1) (X 16 ^ 19) := by
  have u := ninth m h
  rw [show X 16 ^ 19 = X 16 ^ 9 * X 16 * X 16 ^ 9 by group]
  exact (h.total.strip (m 1)).symm.trans ((u.right (m 16)).mul u (m 17))

theorem order :
    let i := X 0*X 0*X 0
    Bound Z η 952 (i*i*(i*i)*(i*i)*X 0) 1 := by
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

theorem rotation : Bound Z η 394 (X 1*X 0*(X 1)⁻¹*(X 0)⁻¹) 1 := by
  have r := turn m h
  have a := third m h
  have u := (((r.mul a (m 0)).mul (r.inv (m 1)) (m 1).inv).mul (a.inv (m 0)) (m 0).inv)
  rw [show X 16 ^ 19 * X 16 ^ 3 * (X 16 ^ 19)⁻¹ * (X 16 ^ 3)⁻¹ = 1 by group] at u
  exact u

include p in
theorem core {z : U d} {w : U k} (mz : Moves Z η 1 z w)
    (e : Bound Z η 18 (z*X 16*z⁻¹*(X 16)⁻¹) 1) :
    Core (Bound Z (28*η) 48) z (X 0) (X 1) (X 0*X 0*X 0) := by
  have price {a b : U d} {i : ℕ} (x : Bound Z η i a b) (q : i ≤ 1344) :
      Bound Z (28*η) 48 a b :=
    (AtVec.mono (x.weaken q p) (by push_cast; linarith only [p]))
  refine ⟨price (replace_right (third m h) (m 0) mz (central e (m 16) 3)) (by decide),
    price (replace_right (turn m h) (m 1) mz (central e (m 16) 19)) (by decide),
    price (rotation m h) (by decide),price (order m h) (by decide)⟩

include p in
theorem both :
    Core (Bound Z (28*η) 48) (X 9) (X 0) (X 1) (X 0*X 0*X 0) ∧
    Core (Bound Z (28*η) 48) (X 9)⁻¹ (X 0) (X 1) (X 0*X 0*X 0) := by
  refine ⟨core m h p (m 9) (h.lamp.weaken (by decide) p),core m h p (m 9).inv ?_⟩
  have u := (h.lamp.conjugate (m 9).inv).flip
  convert u using 1
  group

end

def low (η : ℝ) := 2*(2*(28*η))

theorem apply_lifts {X : Fin 48 → U d} (p : 0 ≤ η) (h : Chord.Pair (Bound Z η 1344) X (-1)) :
    Chord.Single (Bound (Cyclic.State Z) (low η) 48) (Cyclic.Lift X) (-1) := by
  rw [show Bound Z η 1344 = Bound Z (28*η) 48 by
    unfold Bound
    push_cast
    rw [show (1344:ℝ)*η = 48*(28*η) by ring]] at h
  exact Chord.lift (by positivity) (Chord.mirror (by positivity) h)

variable (m : ∀ i, Step η Z Z (X i) (Y i)) (p : 0 ≤ η)
include m p

theorem braid (h : Braid.Rows (Bound Z η 16) X (-1)) :
    TestCore (State Z) (low η) (Lift (Braid.restore X)) := by
  have u := both (fun i => moves (m i)) ⟨h.c3,h.c7,h.c8,h.c9,h.c10⟩ p
  exact triple (by positivity) (double (by positivity) u.1 u.2)

theorem saber (h : BlockBias.Saber.Full (Bound Z η 1) X (-1)) :
    TestCore (State Z) (low η) (Lift (BlockBias.Saber.restore X)) := by
  have u := both (fun i => moves (m i)) ⟨h.c3.weaken (by decide) p,h.c7.weaken (by decide) p,h.c8.weaken (by decide) p,h.c9.weaken (by decide) p,h.c10.weaken (by decide) p⟩ p
  exact triple (by positivity) (double (by positivity) u.1 u.2)

#print axioms braid
#print axioms saber
end
end MIPStar.Connes.Phase3Gap.Minor

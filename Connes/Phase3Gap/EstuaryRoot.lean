import Connes.Phase3Gap.Fare
import Connes.Phase3Gap.RillSaber

/-! The cube relation for the restored letter does not need
a cube relation for the rotation. In the cyclic approximation it
is the cube of s^(19-6*3), so it already holds before restriction. -/
namespace MIPStar.Connes.Phase3Gap.EstuaryRoot
open Square Crest BlockBias.Saber
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 2000000

section
variable (a : Moves Z η 1 (X 0) (Y 0)) (t : Moves Z η 1 (X 1) (Y 1))
  (w : Moves Z η 1 (X 16) (Y 16)) (b : Moves Z η 1 (X 17) (Y 17))
  (h₁ : Bound Z η 16 (X 16*X 16*X 16*(X 0)⁻¹) 1)
  (h₂ : Bound Z η 16 (X 0*X 0*X 0*(X 17)⁻¹) 1)
  (h₃ : Bound Z η 16 (X 17*X 16*X 17*(X 1)⁻¹) 1)
include a h₁

theorem third : Bound Z η 18 (X 0) (X 16 ^ 3) := by
  rw [pow_succ,pow_two]
  exact (h₁.strip a).symm

theorem cubic : Bound Z η 58 (X 0*X 0*X 0) (X 16 ^ 9) := by
  have u := third a h₁
  rw [show X 16 ^ 9 = X 16 ^ 3 * X 16 ^ 3 * X 16 ^ 3 by group]
  exact (u.mul u a).mul u a

include b h₂

theorem ninth : Bound Z η 76 (X 17) (X 16 ^ 9) :=
  (h₂.strip b).symm.trans (cubic a h₁)

include t w h₃

theorem turn : Bound Z η 174 (X 1) (X 16 ^ 19) := by
  have u := ninth a b h₁ h₂
  rw [show X 16 ^ 19 = X 16 ^ 9 * X 16 * X 16 ^ 9 by group]
  exact (h₃.strip t).symm.trans ((u.right w).mul u b)

theorem lift :
    let z := restore X 17
    Bound Z η 968 (z*z*z*(X 0)⁻¹) 1 := by
  have f := (third a h₁).inv a
  have g := turn a t w b h₁ h₂ h₃
  have h := ((((((g.mul f a.inv).mul f a.inv).mul f a.inv).mul f a.inv).mul f a.inv).mul f a.inv)
  have i : Bound Z η 306 (restore X 17) (X 16) := by
    rw [show (X 16 ^ 19)*(X 16 ^ 3)⁻¹*(X 16 ^ 3)⁻¹*(X 16 ^ 3)⁻¹*
        (X 16 ^ 3)⁻¹*(X 16 ^ 3)⁻¹*(X 16 ^ 3)⁻¹ = X 16 by group] at h
    exact h
  have l : Moves Z η 7 (restore X 17) (restore Y 17) :=
    ((((((t.mul a.inv).mul a.inv).mul a.inv).mul a.inv).mul a.inv).mul a.inv)
  have q := ((i.mul i l).mul i l).mul f a.inv
  rw [show X 16 * X 16 * X 16 * (X 16 ^ 3)⁻¹ = 1 by group] at q
  exact q
end

theorem cube (m : ∀ i, Moves Z η (LaneSaber.fee i) (X i) (Y i)) (p : 0 ≤ η)
    (h : RillSaber.Inputs (Bound Z η) X (-1)) :
    let z := restore X 17
    Bound Z η (968*96) (z*z*z*(X 0)⁻¹) 1 := by
  have f (i : Fin 20) (hi : LaneSaber.fee i ≤ 96) : Moves Z (((96:ℕ):ℝ)*η) 1 (X i) (Y i) :=
    moves ((m i).weaken hi p)
  dsimp only
  change (fun i => Bound Z η (i*96)) 968 _ _
  rw [Fare.rescale]
  apply lift (f 0 (by decide)) (f 1 (by decide)) (f 16 (by decide)) (f 17 (by decide))
  · rw [← Fare.rescale]; exact h.c7.weaken (by decide) p
  · rw [← Fare.rescale]; exact h.c8.weaken (by decide) p
  · rw [← Fare.rescale]; exact h.c9.weaken (by decide) p

#print axioms cube
end
end MIPStar.Connes.Phase3Gap.EstuaryRoot

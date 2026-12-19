import Connes.Phase3Wing.LanternRate

/-! Sum the three directional leakages before deciding which Walsh
coefficient to invert. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small
open Win (sign)
open Spill (pair bound)
open Phase3Small.Shift (start)
open Phase3Small.Flow (target)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

theorem select {P Q R : M d} {X Y Z : Rect d k} (p : IsStarProjection P)
    (q : IsStarProjection Q) (r : IsStarProjection R)
    (h₁ : Q*P=0) (h₂ : R*P=0) (h₃ : R*Q=0)
    (a : 0 ≤ A) (e : size X^2 + size Y^2 + size Z^2 ≤ A^2) :
    size (X-P*X + P*(Y+Z)) ≤ A ∨
    size (Y-Q*Y + Q*(X+Z)) ≤ A ∨
    size (Z-R*Z + R*(X+Y)) ≤ A := by
  by_contra! bad
  have f := pow_lt_pow_left₀ bad.1 a (by decide : 2 ≠ 0)
  have g := pow_lt_pow_left₀ bad.2.1 a (by decide : 2 ≠ 0)
  have h := pow_lt_pow_left₀ bad.2.2 a (by decide : 2 ≠ 0)
  linarith only [e,f,g,h,pair q r h₃ X,pair p r h₂ Y,pair p q h₁ Z,
    bound p X Y Z,bound q Y X Z,bound r Z X Y]

set_option maxHeartbeats 700000 in
theorem alice (x : J) (a : I) (hx : x ≠ 0) :
    ∃ u : U d, Square.Close (aliceFee r p) (u.val * start g)
      ((2:ℂ) • (target g x a * start g)) := by
  have small (j : J) : size (Walsh.leak g x a j)^2 ≤ lane r j ^ 2 := by
    have z := relay r x hx j 0
    rw [plus_zero] at z
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (Square.Close.pm z (sign a j)) 2
  have w := (add_le_add (add_le_add (small 0) (small 1)) (small 2)).trans (fee_sq r p)
  have e := select ((g.p 0).Eproj (move 0)) ((g.p 0).Eproj (move 1)) ((g.p 0).Eproj (move 2))
    (Walsh.apart g (j:=1) (m:=0) (by decide)) (Walsh.apart g (j:=2) (m:=0) (by decide))
    (Walsh.apart g (j:=2) (m:=1) (by decide)) (fee_pos r p) w
  have k : 7/4*(4/7*aliceFee r p) = aliceFee r p := by ring
  rcases e with t|t|t
  · rw [← k] at t ⊢
    exact Walsh.ready g x a (j:=0) (m:=1) (n:=2) (by decide) t
  · rw [← k] at t ⊢
    exact Walsh.ready g x a (j:=1) (m:=0) (n:=2) (by decide) t
  · rw [← k] at t ⊢
    exact Walsh.ready g x a (j:=2) (m:=0) (n:=1) (by decide) t

#print axioms alice
end
end MIPStar.Connes.Phase3Wing.Lantern

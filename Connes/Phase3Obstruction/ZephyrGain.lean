import Connes.Phase3Obstruction.ZephyrBound

/-! Replace the two square-root bounds in PrismReach by bounds on
their squares. Only the incoming lamp trajectory in later steps
requires its own separate term. -/
namespace MIPStar.Connes.Phase3Obstruction.Zephyr
open AltPort Crown Weighted Hinge Heat Finset
open Prism (energy)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
variable {d n k q e u w : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d}
variable {a b c h v t : ℝ}

theorem initial (g : Tangent.Metered B n (u*t) a b c Z)
    (h₀ : Brisk.first B n Z ≤ ((u:ℝ)*t)^2) (p : Real.sqrt (energy B Z) ≤ e*h) :
    length B.powers n (mid B n Z)^2 ≤
      (↑(main true e)*h)^2+(↑(drift true u)*t)^2 := by
  have x := Heat.move B.powers n (mid B n Z) Z
  norm_num only [main,drift,if_true,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [pow_le_pow_left₀ (length_pos _ _ _) x 2,
    Prism.pair g.base h₀,Spur.GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),
    sq_nonneg (length B.powers n Z-hsNorm (Z-mid B n Z)),(Real.sqrt_le_iff.mp p).2,
    sq_nonneg ((e:ℝ)*h),sq_nonneg ((u:ℝ)*t)]

theorem later (g : Tangent.Metered B n (u*t) a b c Z)
    (h₀ : Brisk.first B n Z ≤ ((u:ℝ)*t)^2) (p : Real.sqrt (energy B Z) ≤ e*h) :
    hsNorm (Z-mid B n Z)^2 ≤
      (↑(main false e)*h)^2+(↑(drift false u)*t)^2 := by
  norm_num only [main,drift,if_neg (by decide : false ≠ true),Nat.cast_mul,Nat.cast_ofNat]
  have h := (Real.sqrt_le_iff.mp p).2
  unfold energy at h
  linarith only [Spur.GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),
    g.base.root.travel,B.split_cost Z,Prism.shears g.base.hp g.base.hu h₀,
    cost_pos B.H Z,cost_pos B.G Z,sq_nonneg (disp B.r Z),sq_nonneg ((u:ℝ)*t),h,
    sq_nonneg (disp B.t Z),sq_nonneg (disp B.u Z),sq_nonneg (disp B.v Z)]

theorem advance {initial : Bool} (g : Tangent.Metered B n (u*t) a b c Z)
    (h₀ : Brisk.first B n Z ≤ ((u:ℝ)*t)^2)
    (p : Real.sqrt (energy B Z) ≤ e*h) (j : v^2 = h^2+t^2) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hl : initial = true ∨ Real.sqrt (cost B.powers Z) ≤ 54*u*h)
    (m : pass initial e u w) :
    Real.sqrt (energy B (Weighted.block B n Z)) ≤ w*v := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,j]
  have z := g.base.pos
  have u₁ := Prism.gain g le_rfl
  have a₁ := mul_nonneg (length_pos B.powers n (mid B n Z)) z
  cases initial with
  | true =>
    have d := bound m (Zephyr.initial g h₀ p)
    norm_num only [tail,if_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at d
    linarith only [d,u₁,a₁,sq_nonneg ((u:ℝ)*h)]
  | false =>
    have d := bound m (later g h₀ p)
    norm_num only [tail,if_neg (by decide : false ≠ true),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at d
    have l : length B.powers n Z ≤ 420*u*h+61400*(u*t) := by
      apply le_of_sq_le_sq _ (add_nonneg (by positivity) (mul_nonneg (by norm_num) z))
      linarith only [g.base.lamp.travel,(Real.sqrt_le_iff.mp (hl.resolve_left (by decide))).2,
        sq_nonneg ((u:ℝ)*h),sq_nonneg ((u:ℝ)*t),mul_nonneg (show 0 ≤ (u:ℝ)*h by positivity) z]
    linarith only [d,u₁,a₁,mul_le_mul_of_nonneg_right
      ((Heat.move B.powers n (mid B n Z) Z).trans (add_le_add l le_rfl)) z,
      sq_nonneg ((u:ℝ)*h),sq_nonneg ((u:ℝ)*t),sq_nonneg ((u:ℝ)*(h-t))]

#print axioms advance
end MIPStar.Connes.Phase3Obstruction.Zephyr

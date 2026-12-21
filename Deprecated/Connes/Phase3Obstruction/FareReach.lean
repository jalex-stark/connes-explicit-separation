import Connes.Phase3Obstruction.FareGain
import Deprecated.Connes.Phase3Obstruction.FareTravel

/-! After the first cycle the incoming point is already at the end
of a lamp trajectory. Its lamp energy is controlled separately from
the energy of the whole tuple. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
variable {d n k q e u w : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d}
variable {a b c h v t : ℝ}

def slope (initial : Bool) : ℕ := if initial then 36050 else 25100

theorem warm (g : Tangent.Metered B n (u*t) a b c Z)
    (hh : 0 ≤ h) (hl : Real.sqrt (cost B.powers Z) ≤ 54*u*h) :
    length B.powers n (mid B n Z) ≤
      48*Real.sqrt (cost B.G Z)+420*u*h+270000*(u*t) := by
  have p := g.base.pos
  have l : length B.powers n Z ≤ 420*u*h+61400*(u*t) := by
    apply le_of_sq_le_sq _ (add_nonneg (by positivity) (mul_nonneg (by norm_num) p))
    linarith only [g.base.lamp.travel,Real.sqrt_le_iff.mp hl |>.2,
      sq_nonneg ((u:ℝ)*h),sq_nonneg ((u:ℝ)*t),mul_nonneg (show 0 ≤ (u:ℝ)*h by positivity) p]
  have m : hsNorm (Z-mid B n Z) ≤ 48*Real.sqrt (cost B.G Z)+208000*(u*t) := by
    apply le_of_sq_le_sq _ (add_nonneg (by positivity) (mul_nonneg (by norm_num) p))
    linarith only [Spur.GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),
      g.base.root.travel,B.split_cost Z,Fare.shears B Z,cost_pos B.H Z,cost_pos B.G Z,
      sq_nonneg (disp B.r Z),sq_nonneg ((u:ℝ)*t),Real.sq_sqrt (cost_pos B.G Z),
      mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]
  exact (Heat.move B.powers n (mid B n Z) Z).trans (by linarith only [l,m,p])

theorem advance {initial : Bool} (g : Tangent.Metered B n (u*t) a b c Z)
    (p : Real.sqrt (cost B.G Z) ≤ e*h) (j : v^2 = h^2+t^2) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hl : initial = true ∨ Real.sqrt (cost B.powers Z) ≤ 54*u*h)
    (m : slope initial * e*u + 310000000*u^2 ≤ w^2) :
    Real.sqrt (cost B.G (Weighted.block B n Z)) ≤ w*v := by
  have z : (slope initial:ℝ)*e*u + 310000000*(u:ℝ)^2 ≤ (w:ℝ)^2 := by exact_mod_cast m
  have t₁ := mul_le_mul_of_nonneg_right p g.base.pos
  have x := mul_nonneg (show 0 ≤ (e:ℝ)*u by positivity) (sq_nonneg (h-t))
  have y := mul_nonneg (sq_nonneg (u:ℝ)) (sq_nonneg h)
  have y' := mul_nonneg (sq_nonneg (u:ℝ)) (sq_nonneg t)
  have t₂ := mul_le_mul_of_nonneg_right z (show 0 ≤ h^2+t^2 by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,j]
  cases initial with
  | true =>
    rw [show (slope true:ℝ) = 36050 by norm_num [slope]] at t₂
    linarith only [gain g g.base.reach,t₁,x,y,y',t₂,
      mul_nonneg (show 0 ≤ (e:ℝ)*u by positivity) (show 0 ≤ h^2+t^2 by positivity)]
  | false =>
    have l := warm g hh (hl.resolve_left (by decide))
    rw [show (slope false:ℝ) = 25100 by norm_num [slope]] at t₂
    linarith only [gain g l,t₁,x,y,y',t₂,
      mul_nonneg (sq_nonneg (u:ℝ)) (sq_nonneg (h-t)),
      mul_nonneg (show 0 ≤ (e:ℝ)*u by positivity) (show 0 ≤ h^2+t^2 by positivity)]

end MIPStar.Connes.Phase3Obstruction.Fare

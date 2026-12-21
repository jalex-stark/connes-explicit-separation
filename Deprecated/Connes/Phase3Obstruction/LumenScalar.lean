import Deprecated.Connes.Phase3Obstruction.LumenArea
import Deprecated.Connes.Phase3Obstruction.LumenBill

/-! The main part of the terminal movement still permits the
quadratic estimate. The two lower-order terms use the full envelope. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen
open AltPort Crown Weighted Hinge Heat Accel FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d n e q z f b g : ℕ} {x y v a : ℝ}

theorem scalar (hv : v ≤ a) (hx : x ≤ a) (hy : y ≤ a) (hp : 0 ≤ y) (ha : 0 ≤ a)
    (eq : y^2 = x^2 + 15/16*v^2)
    (hbg : b < g) (hg : 4*(36*e)^2+15*g*b ≤ 15*g^2)
    (hf : 18*z*g+18*z*5000*q+5*4750*q*(36*e+b+5000*q) ≤ 5*f^2) :
    (18/5*(z*x) + 4750*(q*a))*(36*e*v+b*x+5000*(q*a)) ≤ (f*a)^2 := by
  have u := Prism.quadratic eq (show (b:ℝ) < g by exact_mod_cast hbg)
    (show 4*(36*(e:ℝ))^2+15*(g:ℝ)*b ≤ 15*(g:ℝ)^2 by exact_mod_cast hg)
  have w : 18*(z:ℝ)*g+18*z*5000*q+5*4750*q*(36*e+b+5000*q) ≤ 5*(f:ℝ)^2 := by
    exact_mod_cast hf
  have t : 36*(e:ℝ)*v+b*x+5000*(q*a) ≤ (36*(e:ℝ)+b+5000*q)*a := by
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) e),
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) b)]
  have i := u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hy 2) (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left i (Nat.cast_nonneg (α:=ℝ) z),
    mul_le_mul_of_nonneg_left t (show 0 ≤ (q:ℝ)*a by positivity),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ (z:ℝ)*q*a by positivity),
    mul_le_mul_of_nonneg_right w (sq_nonneg a)]

end MIPStar.Connes.Phase3Obstruction.Lumen

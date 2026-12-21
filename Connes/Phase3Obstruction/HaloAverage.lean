import Connes.Phase3Obstruction.HaloTest

/-!
Average over the three rotations once more, after the last lamp heat.
For the direct shear the three displacements that enter the average
are exactly t,u,v. The lamp bounds use the local comparison tests.
-/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open AltPort Crown Weighted Hinge Heat Accel FiveSharp Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 710000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Base d} {X : CMatrix d} {q z : ℝ}

theorem turnSquare (r u : UnitaryMatrix d) (X : CMatrix d) :
    3*disp u (rotateMap r X)^2 ≤ disp u X^2 + disp u (act r X)^2 + disp u (act r⁻¹ X)^2 := by
  have a := Tangent.turn r u X
  rw [←disp_ad,←disp_ad,inv_inv] at a
  linarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num) (disp_pos _ _)) a 2,
    sq_nonneg (disp u X-disp u (act r X)),sq_nonneg (disp u X-disp u (act r⁻¹ X)),
    sq_nonneg (disp u (act r X)-disp u (act r⁻¹ X))]

theorem shears (h : Real.sqrt (Prism.energy B X) ≤ z) :
    disp B.t (rotateMap B.r X) ≤ 7/2*z ∧ disp B.r X ≤ 6*z := by
  have a := Tangent.turn B.r B.t X
  change _ ≤ disp B.t X + disp B.u X + disp B.v X at a
  have t := (Prism.bound B X).1.trans (Real.sqrt_le_iff.mp h).2
  have p := (Real.sqrt_nonneg _).trans h
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [t,B.split_cost X,cost_pos B.H X,sq_nonneg (disp B.r X),
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (disp_pos _ _)) a 2,sq_nonneg z,
      sq_nonneg (disp B.t X-disp B.u X),sq_nonneg (disp B.t X-disp B.v X),
      sq_nonneg (disp B.u X-disp B.v X)]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [t,B.split_cost X,cost_pos B.H X,sq_nonneg (disp B.t X),
      sq_nonneg (disp B.u X),sq_nonneg (disp B.v X)]

theorem move [NeZero d] (h : Real.sqrt (Prism.energy B X) ≤ z) :
    hsNorm (X-rotateMap B.r X) ≤ 9/2*z := by
  have p := (Real.sqrt_nonneg _).trans h
  have u := distanceRotate B.r X X
  rw [sub_self,hsNorm_zero] at u
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [u,sq_nonneg z,pow_le_pow_left₀ (disp_pos _ _) (shears h).2 2]

#print axioms shears
#print axioms move
end MIPStar.Connes.Phase3Obstruction.Halo

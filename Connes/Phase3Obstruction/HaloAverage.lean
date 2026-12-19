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

theorem lamp (h : Real.sqrt (cost B.H X) ≤ 80*q) (hq : 0 ≤ q)
    (hx : IsSelfAdjoint X) (a : Passed X (3*q) (smallTest B)) :
    Real.sqrt (cost B.H (rotateMap B.r X)) ≤ 90*q := by
  have z : Compared B X (3*q) := by
    have m : Compared B (act 1 X) (3*q) :=
      from_suffix (fun i => a (.inr (.inl i))) hx 0
    have k : act (1 : UnitaryMatrix d) X = X := by
      change (1:CMatrix d)*X*star (1:CMatrix d) = X
      simp
    rwa [k] at m
  have k : speed B.H X ≤ 360*q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [speed_sq,total_eq]
    linarith only [(Real.sqrt_le_iff.mp h).2,sq_nonneg q]
  have j (Y : CMatrix d) (l : speed B.H Y ≤ speed B.H X+10*(3*q)) :
      totalFive B.H Y ≤ (390*q)^2 := by
    rw [←speed_sq]
    exact pow_le_pow_left₀ (speed_pos _ _) (by linarith only [k,l]) 2
  have t := sum_le_sum (s:=univ) (fun i _ => turnSquare B.r (B.H i) X)
  rw [←mul_sum,sum_add_distrib,sum_add_distrib] at t
  change 3*totalFive B.H (rotateMap B.r X) ≤ totalFive B.H X + totalFive B.H (act B.r X) +
    totalFive B.H (act B.r⁻¹ X) at t
  have u := j _ (Hinge.rotate z (by positivity))
  have v := j _ (Hinge.back z (by positivity))
  rw [total_eq,total_eq] at t
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by linarith only [t,u,v,(Real.sqrt_le_iff.mp h).2,sq_nonneg q]⟩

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

#print axioms lamp
#print axioms shears
#print axioms move
end MIPStar.Connes.Phase3Obstruction.Halo

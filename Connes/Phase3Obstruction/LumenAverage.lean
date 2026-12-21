import Connes.Phase3Obstruction.LumenShade

/-! Sharpen SolarAverage by retaining the shared allowance for
the lamp speed and the not-yet-used rotation tests. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen.Wind
open AltPort Crown Weighted Hinge Heat Accel FiveSharp Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 710000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Base d} {X : CMatrix d} {q z : ℝ}

open Halo (turnSquare)

theorem lamp {u v : ℝ} (h : Real.sqrt (cost B.H X) ≤ 71/10*u)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) (joint : u^2+v^2 ≤ q^2)
    (hx : IsSelfAdjoint X) (a : Passed X (3*v) (smallTest B)) :
    Real.sqrt (cost B.H (rotateMap B.r X)) ≤ 87/10*q := by
  have z : Compared B X (3*v) := by
    have m : Compared B (act 1 X) (3*v) :=
      from_suffix (fun i => a (.inr (.inl i))) hx 0
    have k : act (1 : UnitaryMatrix d) X = X := by
      change (1:CMatrix d)*X*star (1:CMatrix d) = X
      simp
    rwa [k] at m
  have k : speed B.H X ≤ 32*u := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [speed_sq,total_eq]
    linarith only [(Real.sqrt_le_iff.mp h).2,sq_nonneg u]
  have j (Y : CMatrix d) (l : speed B.H Y ≤ speed B.H X+10*(3*v)) :
      totalFive B.H Y ≤ (32*u+30*v)^2 := by
    rw [←speed_sq]
    exact pow_le_pow_left₀ (speed_pos _ _) (by linarith only [k,l]) 2
  have t := sum_le_sum (s:=univ) (fun i _ => turnSquare B.r (B.H i) X)
  rw [←mul_sum,sum_add_distrib,sum_add_distrib] at t
  change 3*totalFive B.H (rotateMap B.r X) ≤ totalFive B.H X + totalFive B.H (act B.r X) +
    totalFive B.H (act B.r⁻¹ X) at t
  have i := j _ (Hinge.rotate z (by positivity))
  have m := j _ (Hinge.back z (by positivity))
  rw [total_eq,total_eq] at t
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by linarith only [t,i,m,(Real.sqrt_le_iff.mp h).2,joint,sq_nonneg (71*u-100*v),sq_nonneg u,sq_nonneg v]⟩

#print axioms lamp
end MIPStar.Connes.Phase3Obstruction.Lumen.Wind

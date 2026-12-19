import Connes.Phase3Obstruction.RayPath

/-! Use the terminal member of Tangent.Metered to improve the bound
in HaloAverage. Transfer the test of the cubic rotation without
any loss because it commutes with the rotation operator. -/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open AltPort Crown Weighted Hinge Heat Accel FiveSharp Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 710000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Base d} {X : CMatrix d} {q z : ℝ}

open Halo (turnSquare)

theorem cube (r : UnitaryMatrix d) (h : WeightedNear X q (r^3) 1) :
    WeightedNear (rotateMap r X) q (r^3) 1 := by
  let A := (r^3).val - (1 : UnitaryMatrix d).val
  have m (u : UnitaryMatrix d) (h : r^3*u = u*r^3) : A*act u X = act u (A*X) := by
    have f : A*u.val = u.val*A := by
      change ((r^3).val-1)*u.val=u.val*((r^3).val-1)
      rw [sub_mul,mul_sub,one_mul,mul_one]
      exact congrArg (fun z : UnitaryMatrix d => z.val-u.val) h
    change A*(u.val*X*star u.val) = u.val*(A*X)*star u.val
    rw [← mul_assoc,← mul_assoc,f,mul_assoc u.val A X]
  have e : A*rotateMap r X = rotateMap r (A*X) := by
    rw [rotate_eq,rotate_eq,Matrix.mul_smul,mul_add,mul_add,m r (by group),m r⁻¹ (by group)]
  change hsNorm (A*rotateMap r X) ≤ _
  rw [e]
  exact (rotate_hs _ _).trans h

theorem lamp (h : Real.sqrt (cost B.H X) ≤ 17*q) (hq : 0 ≤ q)
    (hx : IsSelfAdjoint X) (a : Passed X (3*q) (smallTest B)) :
    Real.sqrt (cost B.H (rotateMap B.r X)) ≤ 24*q := by
  have z : Compared B X (3*q) := by
    have m : Compared B (act 1 X) (3*q) :=
      from_suffix (fun i => a (.inr (.inl i))) hx 0
    have k : act (1 : UnitaryMatrix d) X = X := by
      change (1:CMatrix d)*X*star (1:CMatrix d) = X
      simp
    rwa [k] at m
  have k : speed B.H X ≤ 77*q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [speed_sq,total_eq]
    linarith only [(Real.sqrt_le_iff.mp h).2,sq_nonneg q]
  have j (Y : CMatrix d) (l : speed B.H Y ≤ speed B.H X+10*(3*q)) :
      totalFive B.H Y ≤ (107*q)^2 := by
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

#print axioms cube
#print axioms lamp
end MIPStar.Connes.Phase3Obstruction.Ray

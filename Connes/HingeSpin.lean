module

public import Connes.HingeTurn
public import Connes.HingeTest

@[expose] public section
/-! HINGE §3. A checked list of suffixes transfers the local estimate
to all four translated arguments of the defect form. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Crown.Grid Heat Weighted ConnesSeven Finset
open Accel (from_suffix)

variable {d : ℕ} {B : Base d} {X : CMatrix d} {e q : ℝ}

theorem spin (h : Passed X e (propagation B)) (hx : IsSelfAdjoint X) (he : 0 ≤ e)
    (i : Fin 4) : speed B.H (act (out B i) X) ≤ 9*speed B.H X + 105*e := by
  have p := speed_pos B.H X
  have i0 : Compared B X e := by
    have l : act (1 : UnitaryMatrix d) X = X := by
      change (1 : CMatrix d)*X*star (1 : CMatrix d) = X
      simp
    have m : Compared B (act 1 X) e := from_suffix h hx 0
    rwa [l] at m
  have i1 : Compared B (act B.r⁻¹ X) e := from_suffix h hx 1
  have i2 : Compared B (act B.r X) e := from_suffix h hx 2
  have i3 : Compared B (act B.t⁻¹ (act B.r⁻¹ X)) e := by
    rw [← act_mul]; exact from_suffix h hx 3
  have i4 : Compared B (act B.t⁻¹ (act B.r X)) e := by
    rw [← act_mul]; exact from_suffix h hx 4
  fin_cases i
  · exact (rotate i0 he).trans (by linarith only [p,he])
  · exact (shear i0 he).trans (by linarith only [he])
  · change speed B.H (act (ad B.r B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,act_mul,act_mul]
    linarith only [rotate i0 he,shear i1 he,back i3 he]
  · change speed B.H (act (ad B.r⁻¹ B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,inv_inv,act_mul,act_mul]
    linarith only [back i0 he,shear i2 he,rotate i4 he]

theorem speed_after (hq : 0 ≤ q) (a : Real.sqrt (cost B.powers X) ≤ 17*q) :
    speed B.H X ≤ 157*q := by
  have t := sum_le_sum (s:=univ) (fun i _ => adjacent (B.H i) X)
  rw [← mul_sum,← mul_sum,← B.sum_pow (fun z => disp z X ^ 2),cost_sum B.powers X] at t
  norm_num at t
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq,totalFive]
  linarith only [t,cost_upper a,sq_nonneg q]

theorem moved (h : Passed X (8*q) (propagation B)) (hx : IsSelfAdjoint X) (hq : 0 ≤ q)
    (a : Real.sqrt (cost B.powers X) ≤ 17*q) (i : Fin 4) :
    Real.sqrt (cost B.powers (act (out B i) X)) ≤ 5550*q := by
  let Y := act (out B i) X
  have t : speed B.H Y ≤ 2253*q := by
    linarith only [spin h hx (by positivity) i,speed_after hq a]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have p := pow_le_pow_left₀ (speed_pos _ _) t 2
  rw [speed_sq,totalFive] at p
  change cost B.powers Y ≤ _
  linarith only [B.powers_le Y,p,sq_nonneg q]

#print axioms spin
#print axioms moved
end MIPStar.Connes.Hinge

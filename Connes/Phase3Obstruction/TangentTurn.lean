import Connes.Phase3Obstruction.JoinInput
import Connes.Phase3Obstruction.TangentGap

/-! As in CrownTwirlBound, displace the rotated average by the
sum of the three displacements divided by three. Keep this sum
throughout and charge its square to the shear energy. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown ConnesSeven Weighted Heat Hinge Finset Accel
variable {d : ℕ} {B : Base d} {X : CMatrix d} {e s : ℝ}

theorem turn (r z : UnitaryMatrix d) (X : CMatrix d) :
    3*disp z (rotateMap r X) ≤ disp z X + disp (ad r z) X + disp (ad r⁻¹ z) X := by
  rw [← disp_ad,← disp_ad,inv_inv]
  unfold disp
  rw [rotate_eq, act_scale, map_add, map_add, ← smul_sub, add_sub_add_comm,
    add_sub_add_comm (act z X), hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  have h := hsNorm_add_le (act z X-X) (act z (act r X)-act r X)
  have k := hsNorm_add_le ((act z X-X)+(act z (act r X)-act r X))
    (act z (act r⁻¹ X)-act r⁻¹ X)
  linarith only [h,k]

theorem trio (B : Base d) (h : Passed X e (rotation B)) (hx : IsSelfAdjoint X) (he : 0 ≤ e)
    (hs : Real.sqrt (cost B.shears X) ≤ s) :
    B.Other (rotateMap B.r X) (17/6*s+2*e) ∧ disp B.r (rotateMap B.r X) ≤ 2*e := by
  have p := (Real.sqrt_nonneg _).trans hs
  have m : (disp B.t X)^2 + (disp B.u X)^2 + (disp B.v X)^2 ≤ 24*s^2 := by
    have t := cost_sum B.shears X
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at t
    change disp B.t X ^ 2 + (disp B.p X ^ 2 + (disp B.q X ^ 2 +
      (disp B.u X ^ 2 + (disp B.v X ^ 2 + disp (ck B.v B.t) X ^ 2)))) =
        4*6*cost B.shears X at t
    linarith only [t,cost_upper hs,sq_nonneg (disp B.p X),sq_nonneg (disp B.q X),
      sq_nonneg (disp (ck B.v B.t) X)]
  have k : disp B.t X + disp B.u X + disp B.v X ≤ 17/2*s := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [m,sq_nonneg (disp B.t X-disp B.u X),sq_nonneg (disp B.t X-disp B.v X),
      sq_nonneg (disp B.u X-disp B.v X),sq_nonneg s]
  have pu : disp (ad B.r B.u) X ≤ disp B.v X+2*e := (h 1).disp hx
  have pv : disp (ad B.r⁻¹ B.v) X ≤ disp B.u X+2*e := (h 2).disp hx
  have g := turn_fixed h hx
  refine ⟨⟨g.trans (by linarith only [p]),?_,?_,?_⟩,g⟩
  · have a := turn B.r B.t X
    change _ ≤ disp B.t X + disp B.u X + disp B.v X at a
    linarith only [a,k,he]
  · have a := turn B.r B.u X
    rw [show ad B.r⁻¹ B.u = B.t by rw [Base.u,ad_cancel']] at a
    linarith only [a,k,pu,he]
  · have a := turn B.r B.v X
    rw [show ad B.r B.v = B.t by rw [Base.v,ad_cancel]] at a
    linarith only [a,k,pv,he]

#print axioms trio
end MIPStar.Connes.Phase3Obstruction.Tangent

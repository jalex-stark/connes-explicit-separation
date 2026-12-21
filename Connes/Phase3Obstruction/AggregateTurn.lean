import Connes.Phase3Obstruction.OrientedGap
import Connes.Phase3Obstruction.Heat31
import Connes.Phase3Obstruction.FlexLines
import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget
import Connes.Phase3Obstruction.JointInterface

/-! Adapt Accel.Controls and HingeTurn/Spin, using the smaller exceptional
coefficient of Minor and retaining the additive rotation error. -/
namespace MIPStar.Connes.Phase3Obstruction.Aggregate
open AltPort Crown ConnesSeven Weighted Heat Hinge Finset Accel
variable {d : ℕ} {B : Base d} {X : CMatrix d} {e s : ℝ}

theorem turnOther (h : Passed X e (rotation B)) (hx : IsSelfAdjoint X) (he : 0 ≤ e)
    (hs : Real.sqrt (cost B.shears X) ≤ s) :
    B.Other (rotateMap B.r X) (5*s+2*e) := by
  have p := (Real.sqrt_nonneg _).trans hs
  have m (i : Fin 6) : disp (B.shears i) X ≤ 5*s :=
    (disp_le_sqrt _ _ _ (k:=5) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))
  have ht : disp B.t X ≤ 5*s := m 0
  have hu : disp B.u X ≤ 5*s := m 3
  have hv : disp B.v X ≤ 5*s := m 4
  have pu : disp (ad B.r B.u) X ≤ 5*s+2*e :=
    ((h 1).disp hx).trans (by change disp B.v X + 2*e ≤ _; linarith only [hv,p,he])
  have pv : disp (ad B.r⁻¹ B.v) X ≤ 5*s+2*e :=
    ((h 2).disp hx).trans (by change disp B.u X + 2*e ≤ _; linarith only [hu,p,he])
  have a1 : disp B.t X ≤ 5*s+2*e := by linarith only [ht,p,he]
  have a2 : disp B.u X ≤ 5*s+2*e := by linarith only [hu,p,he]
  have a3 : disp B.v X ≤ 5*s+2*e := by linarith only [hv,p,he]
  refine ⟨(turn_fixed h hx).trans (by linarith only [p,he]), disp_rotate _ _ a1 a2 a3,
    disp_rotate _ _ a2 pu ?_, disp_rotate _ _ a3 ?_ pv⟩
  · rw [Base.u, ad_cancel']; exact a1
  · rw [Base.v, ad_cancel]; exact a1

theorem tilt (g : Compared B X e) (he : 0 ≤ e) :
    speed B.H (act B.t⁻¹ X) ≤ 81/10*speed B.H X + 5*e := by
  apply minorException he 3
  · rw [disp_ad]
    apply (g 10).trans
    apply add_le_add_left
    change disp (ck (ck B.c B.a) (ck B.b B.d1)) X ≤ _
    have v : disp B.c X + disp B.a X + disp B.b X + disp B.d1 X ≤ 2*speed B.H X :=
      Moves.four_sum (initial B) X
    linarith only [disp_ck (ck B.c B.a) (ck B.b B.d1) X,disp_ck B.c B.a X,
      disp_ck B.b B.d1 X,v]
  intro j hj
  rw [disp_ad]
  fin_cases j
  · exact g 6
  · exact g 7
  · exact g 8
  · exact (hj rfl).elim
  · exact g 9

theorem spinBound (h : Passed X e (propagation B)) (hx : IsSelfAdjoint X) (he : 0 ≤ e)
    (i : Fin 4) : speed B.H (act (out B i) X) ≤ 81/10*speed B.H X + 96*e := by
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
  · exact (tilt i0 he).trans (by linarith only [he])
  · change speed B.H (act (ad B.r B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,act_mul,act_mul]
    linarith only [rotate i0 he,tilt i1 he,back i3 he]
  · change speed B.H (act (ad B.r⁻¹ B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,inv_inv,act_mul,act_mul]
    linarith only [back i0 he,tilt i2 he,rotate i4 he]

#print axioms spinBound
end MIPStar.Connes.Phase3Obstruction.Aggregate

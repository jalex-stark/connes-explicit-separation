import Connes.Phase3Obstruction.SolarSplit

/-! Adapt SpurInputs to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Day
open Dawn (lampCost lampCostPos lampCostGap)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Paid (last readFirst readLast lanes)
open Credit (readChecks)
set_option maxHeartbeats 630000
set_option maxRecDepth 12000
variable {d n m : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {a q t : ℝ}

structure GainInputs (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop where
  pos : 0 ≤ q
  lamp : Lamp.Pace B.powers n (4/3*q) Z
  root : Shear.Pace B.shears n (11*q) Z
  mid_cost : Lamp.Pace B.powers n (1/5*q) (mid B n Z)
  other : B.Other (mid B n Z) (5*(27*(11*q))+2*(8*q))
  tests : Passed (Weighted.block B n Z) (3*q) (propagation B)
  start : Passed Z (8*q) (targetTest B)
  self : IsSelfAdjoint (Weighted.block B n Z)
  init : IsSelfAdjoint Z

namespace GainInputs
variable (c : GainInputs B n q Z)
include c

omit c in
theorem midpoint :
    hsNorm (Z-mid B n Z)^2 ≤ length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 := by
  have b := distanceRotate B.r Z (heat B.shears n Z)
  have t := distanceHeat B.shears n Z Z
  rw [sub_self,hsNorm_zero] at t
  rw [mid,Module.End.mul_apply]
  linarith only [b,t]

theorem atMid (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 1501*q := by
  rw [show (1501:ℝ)*q = 5*(27*(11*q))+2*(8*q) by ring]
  fin_cases i
  · exact c.other.1
  · exact c.other.2.1
  · exact c.other.2.2.1
  · exact c.other.2.2.2

theorem atEnd : speed B.H (Weighted.block B n Z) ≤ 178*q := by
  have p := c.pos
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq]
  have t : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 27*q :=
    c.mid_cost.close.trans (by linarith only [p])
  linarith only [quadLamps B.sum_pow (Weighted.block B n Z),cost_upper t,sq_nonneg q]

end GainInputs

structure Metered (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop extends GainInputs B n q Z where
  active : Orders B (3*q) Z
  hp : 0 ≤ Z
  hu : Z ≤ 1
  steps : n = 15000

theorem light {X : CMatrix d} (hn : n = 15000) (hm : m ≤ 124) (B : Base d) (ha : 0 ≤ a)
    (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (hf : ∑ i : Fin (n+1), evaluate (lampCost B) (heat B.powers i.val X) ≤ (1/5*budget m a)^2) :
    Lamp.Pace B.powers n (1/5*budget m a) X := by
  rw [show 1/5 * budget m a = budget m (1/5*a) by exact mul_left_comm _ _ _] at hf ⊢
  exact Lamp.payPace hn hm (lampCost B) (lampCostPos B) (by positivity)
    (by linarith only [ha,hx]) hp hu (lampCostGap B) hf

theorem inputs (u : Paid.first B n Z ≤ (budget m a)^2)
    (v : last B n (Weighted.block B n Z) ≤ (budget m a)^2)
    (hn : n = 15000) (hm : m ≤ 124) (ha : 0 ≤ a)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*a) :
    Metered B n (budget m a) Z := by
  have w := sound_block B n
  have b := sound_mid B n
  have h₀ := budget_nonneg m ha
  obtain ⟨u0,u1,u2⟩ := readFirst hp u
  obtain ⟨_,v1⟩ := readLast (w.pos hp) v
  have h3 : 0 ≤ 3*budget m a := by positivity
  obtain ⟨s0,s1⟩ := readChecks hp hu h3 u2
  obtain ⟨_,t⟩ := readChecks (w.pos hp) (w.le_one hu) h3 v1
  refine ⟨?_,s0,hp,hu,hn⟩
  obtain ⟨f₀,f₁,f₂⟩ := lanes u0
  have r : Shear.Pace B.shears n (11*budget m a) Z :=
    Shear.payMultiple hn (by omega) (shearPrice B) (shearPositive B) ha hx hp hu (Solar.shearLocal B) (by norm_num) f₀
  refine ⟨h₀,
    Lamp.payMultiple hn hm (lampCost B) (lampCostPos B) ha (by linarith) hp hu (lampCostGap B) (by norm_num) f₁,r,
    light hn hm B ha ((b.hs Z).trans hx) (b.pos hp)
      (b.le_one hu) f₂,?_,fun i => t (.inr (.inl i)),?_,
    (w.pos hp).isSelfAdjoint,hp.isSelfAdjoint⟩
  · have th : Passed (heat B.shears n Z) (8*budget m a) (smallTest B) := by
      rw [Slots.slotTip] at u1
      have f := sound_track B (0,tipTime n 1)
      have z : Passed (track B (0,tipTime n 1) Z) (8*budget m a) (smallTest B) := by
        apply extras_bound B (f.pos hp) (f.le_one hu) (by positivity)
        linarith only [u1]
      exact z
    exact Aggregate.turnOther (B:=B) (e:=8*budget m a) (fun i => th (.inl i))
      ((sound_heat B.shears n).pos hp).isSelfAdjoint (by positivity) r.close
  · intro i
    exact ((s1) (.inr (.inr i))).mono (by linarith only [h₀])

theorem step (u : Paid.first B n Z ≤ q^2) (v : last B n (Weighted.block B n Z) ≤ q^2)
    (hn : n = 15000) (hm : m ≤ 124) (ht : 0 ≤ t) (hq : budget m t ≤ q)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*t) :
    Metered B n q Z := by
  let a := q/tiny m
  have ha : t ≤ a := (le_div_iff₀' (tiny_pos m)).mpr hq
  have e : q = budget m a := by unfold Weighted.budget a; field_simp [(tiny_pos m).ne']
  rw [e] at u v ⊢
  exact inputs u v hn hm (ht.trans ha) hp hu (hx.trans (by linarith))

#print axioms step
end MIPStar.Connes.Phase3Obstruction.Solar.Day

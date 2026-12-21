import Deprecated.Connes.Phase3Obstruction.DawnSplit

/-! Adapt SpurInputs to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Day
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Paid (last readFirst readLast lanes)
open Credit (readChecks)
set_option maxHeartbeats 630000
set_option maxRecDepth 12000
variable {d n m : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {a q t : ℝ}

structure Metered (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop extends Spur.GainInputs B n q Z where
  active : Orders B (3*q) Z
  hp : 0 ≤ Z
  hu : Z ≤ 1
  steps : n = 50000

theorem gap (B : Base d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Sharp.Gap B.powers (712*Real.sqrt (lampCost B X)) X := by
  have h := lampCostGap B hp hu
  unfold Sharp.Gap at h ⊢
  linarith only [h,sq_nonneg (Real.sqrt (lampCost B X))]

theorem inputs (u : Paid.first B n Z ≤ (budget m a)^2)
    (v : last B n (Weighted.block B n Z) ≤ (budget m a)^2)
    (hn : n = 50000) (hm : m ≤ 165) (ha : 0 ≤ a)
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
  have r : Spur.Shear.Pace B.shears n (24*budget m a) Z :=
    Spur.Shear.payMultiple hn hm (shearPrice B) (shearPositive B) ha hx hp hu (Spur.shearLocal B) (by norm_num) f₀
  refine ⟨h₀,
    Brisk.Lamp.payMultiple hn hm (lampCost B) (lampCostPos B) ha hx hp hu (gap B) (by norm_num) f₁,r,
    Brisk.Lamp.payPace hn hm (lampCost B) (lampCostPos B) ha ((b.hs Z).trans hx) (b.pos hp)
      (b.le_one hu) (gap B) f₂,?_,fun i => t (.inr (.inl i)),?_,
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
    (hn : n = 50000) (hm : m ≤ 165) (ht : 0 ≤ t) (hq : budget m t ≤ q)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*t) :
    Metered B n q Z := by
  let a := q/tiny m
  have ha : t ≤ a := (le_div_iff₀' (tiny_pos m)).mpr hq
  have e : q = budget m a := by unfold Weighted.budget a; field_simp [(tiny_pos m).ne']
  rw [e] at u v ⊢
  exact inputs u v hn hm (ht.trans ha) hp hu (hx.trans (by linarith))

#print axioms step
end MIPStar.Connes.Phase3Obstruction.Dawn.Day

import Connes.Phase3Obstruction.JoinSplit
import Deprecated.Connes.Phase3Obstruction.SpurGain

/-! Apply separate error allowances to the shear and lamp trajectories.
The fixed lower bound for each comes from half the original budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Joint
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Positive (lampCost lampCostPos)
set_option maxHeartbeats 970000
set_option maxRecDepth 16000
variable {d n m : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {a b u q t : ℝ}

structure Metered (B : Base d) (n : ℕ) (q a b u : ℝ) (Z : CMatrix d) : Prop where
  base : Spur.Metered B n q Z
  left : 0 ≤ a
  right : 0 ≤ b
  extra : 0 ≤ u
  other : B.Other (mid B n Z) (5*(32*(24*a))+2*(8*q))
  lamp : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 27*b
  orders : Orders B (3*u) (Weighted.block B n Z)
  tests : Passed (Weighted.block B n Z) (3*u) (propagation B)
  cap : a^2 + b^2 + u^2 +
    4/25*(∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) (Weighted.block B n Z)) ≤ q^2

theorem step (h : Brisk.first B n Z + Brisk.last B n (Weighted.block B n Z) + (budget m t)^2 ≤ q^2)
    (hn : n = 50000) (hm : m ≤ 164) (ht : 0 ≤ t) (hq : budget m t ≤ q)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*t) :
    ∃ a b u, Metered B n q a b u Z := by
  have w := sound_block B n
  have y := sound_mid B n
  have hq' := (budget_nonneg m ht).trans hq
  have f : Brisk.first B n Z ≤ q^2 :=
    by linarith only [h,Brisk.lastPos B n (w.pos hp),sq_nonneg (budget m t)]
  have l : Brisk.last B n (Weighted.block B n Z) ≤ q^2 :=
    by linarith only [h,Brisk.firstPos B n hp,sq_nonneg (budget m t)]
  obtain ⟨a,b,u,ha,hb,hu',a₀,b₀,l₁,l₂,v,c⟩ := split hp (w.pos hp) h
  obtain ⟨o,p⟩ := Credit.readChecks (w.pos hp) (w.le_one hu)
    (show 0 ≤ 3*u by positivity) v
  refine ⟨a,b,u,Spur.step f l hn (by omega) ht hq hp hu hx,ha,hb,hu',?_,?_,o,
    (fun i => p (.inr (.inl i))),c⟩
  · let r := a/tiny (m+1)
    have hr : t ≤ r := (le_div_iff₀' (tiny_pos _)).mpr a₀
    have e : a = budget (m+1) r := by unfold Weighted.budget r;field_simp [(tiny_pos _).ne']
    rw [e] at l₁ ⊢
    have g : Spur.Shear.Pace B.shears n (24*budget (m+1) r) Z :=
      Spur.Shear.payMultiple hn (by omega) (shearPrice B) (shearPositive B) (ht.trans hr)
        (hx.trans (by linarith)) hp hu (Spur.shearLocal B) (by norm_num) l₁
    have th : Passed (heat B.shears n Z) (8*q) (smallTest B) := by
      have n₁ := (Brisk.readFirst hp f).2.1
      rw [Aggregate.slotTip] at n₁
      have g := sound_track B (0,tipTime n 1)
      have z : Passed (track B (0,tipTime n 1) Z) (8*q) (smallTest B) := by
        apply extras_bound B (g.pos hp) (g.le_one hu) (by positivity)
        linarith only [n₁]
      exact z
    exact Aggregate.turnOther (B:=B) (e:=8*q) (fun i => th (.inl i))
      ((sound_heat B.shears n).pos hp).isSelfAdjoint (by positivity) g.close
  · let r := b/tiny (m+1)
    have hr : t ≤ r := (le_div_iff₀' (tiny_pos _)).mpr b₀
    have e : b = budget (m+1) r := by unfold Weighted.budget r;field_simp [(tiny_pos _).ne']
    rw [e] at l₂ ⊢
    exact (Brisk.Lamp.payPace hn (m:=m+1) (by omega) (lampCost B) (lampCostPos B)
      (ht.trans hr) ((y.hs Z).trans (hx.trans (by linarith))) (y.pos hp)
      (y.le_one hu) (Sharp.lampCostGap B) l₂).close

end MIPStar.Connes.Phase3Obstruction.Joint

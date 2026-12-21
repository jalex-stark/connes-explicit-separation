import Connes.Phase3Obstruction.AggregateFleet
import Deprecated.Connes.Phase3Obstruction.PositiveRate
import Deprecated.Connes.Phase3Obstruction.OrientedMain

/-! Declarations formerly in `Connes.Phase3Obstruction.AggregateFleet` that no main theorem uses. -/

/-!
The slot and fleet arguments of Fund, Fleet and GainInputs
with a half-length path at each translated point.
-/
namespace MIPStar.Connes.Phase3Obstruction.Aggregate
open AltPort Crown Weighted Hinge Accel Finset
open Positive (lampCost lampCostGap lampCostPos)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
noncomputable section

variable {d n k i : ℕ} {X Y : CMatrix d} {q v : ℝ}

variable [NeZero d]

end

open AltPort Crown Weighted Hinge Accel Finset
open Positive (lampCost lampCostGap lampCostPos)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} {X Y : CMatrix d} {q v : ℝ}

def Fleet (B : Base d) (n k : ℕ) (q : ℝ) (X : CMatrix d) : Prop :=
  ∀ i ≤ k, ∀ j : Slot, factor j * slotPrice B n j ((Weighted.block B n ^ i) X) ≤ q^2

variable {B : Base d}

theorem Fleet.shift (h : Fleet B n k q X) {l : ℕ} (hi : i+l ≤ k) :
    Fleet B n l q ((Weighted.block B n ^ i) X) := by
  intro t ht j
  have m := h (t+i) (by omega) j
  rwa [pow_add,Module.End.mul_apply] at m

theorem Fleet.here (u : Fleet B n k q X) (j : Slot) :
    factor j * slotPrice B n j X ≤ q^2 := by
  simpa only [pow_zero,Module.End.one_apply] using u 0 (Nat.zero_le _) j

variable [NeZero d]

omit [NeZero d] in
theorem Fleet.begin (u : Fleet B n k q X) (hq : 0 ≤ q) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Passed X q (smallTest B) := by
  have m := u.here (.inr (.inr 0))
  rw [slotTip, factor, if_pos rfl,tipTime,if_pos rfl,track_zero] at m
  apply extras_bound B hp hu (by positivity)
  linarith only [m]

theorem Fleet.tip (u : Fleet B n k q X) (hq : 0 ≤ q) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Passed (heat B.shears n X) (8*q) (smallTest B) := by
  have m := u.here (.inr (.inr 1))
  rw [slotTip, factor, if_neg (by decide : (1:Fin 2) ≠ 0),one_mul] at m
  have w := sound_track B (0,tipTime n 1)
  have t : Passed (track B (0,tipTime n 1) X) (8*q) (smallTest B) := by
    apply extras_bound B (w.pos hp) (w.le_one hu) (by positivity)
    linarith only [m]
  exact t

end

open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 420000
set_option maxRecDepth 12000

variable {d n k h m : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {X Z : CMatrix d} {a q : ℝ} {B : Base d}

structure GainInputs (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop where
  pos : 0 ≤ q
  lamp : Pace B.powers n (8*q) Z
  root : Pace B.shears n (24*q) Z
  mid_cost : Pace B.powers n q (mid B n Z)
  other : B.Other (mid B n Z) (5*(23*(24*q))+2*(8*q))
  tests : Passed (Weighted.block B n Z) q (propagation B)
  start : Passed Z (8*q) (targetTest B)
  self : IsSelfAdjoint (Weighted.block B n Z)
  init : IsSelfAdjoint Z

omit [NeZero d] in
theorem Fleet.main (u : Fleet B n k q X) :
    (∑ t : Fin (n+1), evaluate (shearPrice B) (heat B.shears t.val X)) ≤ (24*q)^2 ∧
    (∑ t : Fin (n+1), evaluate (lampCost B) (heat B.powers t.val X)) ≤ (8*q)^2 ∧
    (∑ t : Fin (n+1), evaluate (lampCost B) (heat B.powers t.val (mid B n X))) ≤ q^2 := by
  have t (i : Fin 3) : factor (.inl i) *
      (∑ j : Fin (n+1), evaluate (lanePrice B i) (Weighted.track B (i,j) X)) ≤ q^2 := by
    have a := u.here (.inl i)
    rw [slotLane] at a
    exact a
  have m (i : Fin 3) (c : ℝ) (hc : factor (.inl i) * c^2 = 1)
      (hp : 0 < factor (.inl i)) :
      (∑ j : Fin (n+1), evaluate (lanePrice B i) (Weighted.track B (i,j) X)) ≤ (c*q)^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_pow,← mul_assoc,hc,one_mul]
    exact t i
  refine ⟨m 0 24 (by norm_num [factor]) (by norm_num [factor]),
    m 1 8 (by norm_num [factor]) (by norm_num [factor]),?_⟩
  have p := t 2
  rw [show factor (.inl 2) = 1 by rw [factor, if_neg (by decide : (2:Fin 3) ≠ 0), if_neg (by decide : (2:Fin 3) ≠ 1)],one_mul] at p
  exact p

theorem Fleet.inputs (u : Fleet B n k (budget m a) Z)
    (hn : n = 150000) (hm : m ≤ 165) (hk : 1 ≤ k) (ha : 0 ≤ a)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*a) :
    GainInputs B n (budget m a) Z := by
  have w := sound_block B n
  have b := sound_mid B n
  have v : Fleet B n 0 (budget m a) (Weighted.block B n Z) := by
    have p := u.shift (i:=1) (l:=0) hk
    rwa [pow_one] at p
  have h₀ := budget_nonneg m ha
  obtain ⟨f₀,f₁,f₂⟩ := u.main
  have r : Pace B.shears n (24*budget m a) Z :=
    payMultiple hn hm (shearPrice B) (shearPositive B) ha hx hp hu (shearLocal B) (by norm_num) f₀
  have t := v.begin h₀ (w.pos hp) (w.le_one hu)
  refine ⟨h₀,
    payMultiple hn hm (lampCost B) (lampCostPos B) ha hx hp hu (lampCostGap B) (by norm_num) f₁,r,
    payPace hn hm (lampCost B) (lampCostPos B) ha ((b.hs Z).trans hx) (b.pos hp)
      (b.le_one hu) (lampCostGap B) f₂,?_,fun i => t (.inr (.inl i)),?_,
    (w.pos hp).isSelfAdjoint,hp.isSelfAdjoint⟩
  · have th := u.tip h₀ hp hu
    exact turnOther (B:=B) (e:=8*budget m a) (fun i => th (.inl i))
      ((sound_heat B.shears n).pos hp).isSelfAdjoint (by positivity) r.close
  · intro i
    exact ((u.begin h₀ hp hu) (.inr (.inr i))).mono (by linarith only [h₀])

end MIPStar.Connes.Phase3Obstruction.Aggregate

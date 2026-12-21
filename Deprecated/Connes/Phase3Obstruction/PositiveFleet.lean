import Connes.Phase3Obstruction.JointInterface
import Deprecated.Connes.Phase3Obstruction.Exchange

/-!
The slot and fleet arguments of Fund, Fleet and GainInputs
with the direct lamp price from JointGap and revised slot weights.
-/
namespace MIPStar.Connes.Phase3Obstruction.Positive
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
noncomputable section

variable {d n k i : ℕ} {X Y : CMatrix d} {q v : ℝ}

def factor : Slot → ℝ
  | .inl j => if j = 0 then 1/324 else if j = 1 then 1/64 else 1
  | .inr (.inl _) => 4/9
  | .inr (.inr j) => if j = 0 then 256 else 1

theorem factorPos (j : Slot) : 0 ≤ factor j := by
  rcases j with (j|j|j)
  · fin_cases j <;> norm_num [factor]
  · norm_num [factor]
  · fin_cases j <;> norm_num [factor]

def lanePrice (B : Base d) (j : Fin 3) : Charge d :=
  if j = 0 then shearPrice B else lampCost B

def slotPrice (B : Base d) (n : ℕ) : Slot → Charge d
  | .inl j => ∑ t : Fin (n+1), (lanePrice B j).comp ((track B (j,t)).restrictScalars ℝ)
  | .inr (.inl j) => ∑ t : Fin (n+1),
      (lampCost B).comp ((probeAt B n 0 j t).restrictScalars ℝ)
  | .inr (.inr j) => (1/64:ℝ) • (extras B).comp
      ((track B (0,tipTime n j)).restrictScalars ℝ)

theorem evalFamily (n : ℕ) (J : Charge d) (T : Fin (n+1) → Chan d) (X : CMatrix d) :
    (∑ t, J.comp ((T t).restrictScalars ℝ)) X = ∑ t, J (T t X) := by
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply]

theorem slotLane (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 3) :
    slotPrice B n (.inl j) X =
      ∑ t : Fin (n+1), lanePrice B j (track B (j,t) X) := by
  rw [slotPrice]
  exact evalFamily n (lanePrice B j) (fun t => track B (j,t)) X

theorem slotMove (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 4) :
    slotPrice B n (.inr (.inl j)) X =
      ∑ t : Fin (n+1), lampCost B (probeAt B n 0 j t X) := by
  rw [slotPrice]
  exact evalFamily n (lampCost B) (fun t => probeAt B n 0 j t) X

theorem slotTip (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 2) :
    slotPrice B n (.inr (.inr j)) X = 1/64 * extras B (track B (0,tipTime n j) X) := rfl

variable [NeZero d]

theorem slotPositive (B : Base d) (n : ℕ) (j : Slot) (hp : 0 ≤ X) :
    0 ≤ slotPrice B n j X := by
  rcases j with (j|j|j)
  · rw [slotLane]
    apply sum_nonneg
    intro t _
    have u := (sound_track B (j,t)).pos hp
    unfold lanePrice
    split
    · exact shearPositive B u
    · exact lampCostPos B u
  · rw [slotMove]
    exact sum_nonneg fun t _ => lampCostPos B ((sound_probe _ _ _ _ _).pos hp)
  · rw [slotTip]
    exact mul_nonneg (by norm_num) (extras_pos B ((sound_track _ _).pos hp))

end

open AltPort Crown Weighted Hinge Accel Finset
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
    Passed X (q/2) (smallTest B) := by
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
  root : Pace B.shears n (18*q) Z
  mid_cost : Pace B.powers n q (mid B n Z)
  moved_cost : ∀ i, Pace B.powers n (3/2*q) (act (out B i) (Weighted.block B n Z))
  other : B.Other (mid B n Z) (9*(23*(18*q)))
  tests : Passed (Weighted.block B n Z) (q/2) (propagation B)
  start : Passed Z (8*q) (targetTest B)
  self : IsSelfAdjoint (Weighted.block B n Z)
  init : IsSelfAdjoint Z

omit [NeZero d] in
theorem Fleet.moved (u : Fleet B n k q X) (i : Fin 4) :
    (∑ t : Fin (n+1), evaluate (lampCost B)
      (heat B.powers t.val (act (out B i) X))) ≤ (3/2*q)^2 := by
  have p := u.here (.inr (.inl i))
  rw [slotMove, factor] at p
  suffices (∑ t : Fin (n+1), evaluate (lampCost B) (probeAt B n 0 i t X)) ≤ (3/2*q)^2 by
    simpa only [probeAt,pow_zero,Module.End.mul_apply,Module.End.one_apply] using this
  unfold evaluate
  linarith only [p]

omit [NeZero d] in
theorem Fleet.main (u : Fleet B n k q X) :
    (∑ t : Fin (n+1), evaluate (shearPrice B) (heat B.shears t.val X)) ≤ (18*q)^2 ∧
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
  refine ⟨m 0 18 (by norm_num [factor]) (by norm_num [factor]),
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
  have r : Pace B.shears n (18*budget m a) Z :=
    payMultiple hn hm (shearPrice B) (shearPositive B) ha hx hp hu (shearLocal B) (by norm_num) f₀
  have t := v.begin h₀ (w.pos hp) (w.le_one hu)
  refine ⟨h₀,
    payMultiple hn hm (lampCost B) (lampCostPos B) ha hx hp hu (lampCostGap B) (by norm_num) f₁,r,
    payPace hn hm (lampCost B) (lampCostPos B) ha ((b.hs Z).trans hx) (b.pos hp)
      (b.le_one hu) (lampCostGap B) f₂,?_,?_,fun i => t (.inr (.inl i)),?_,
    (w.pos hp).isSelfAdjoint,hp.isSelfAdjoint⟩
  · intro i
    have z := (sound_act (out B i)).mult w
    exact payMultiple (U:=B.powers) (X:=act (out B i) (Weighted.block B n Z)) hn hm
      (lampCost B) (lampCostPos B) ha ((z.hs Z).trans hx) (z.pos hp)
      (z.le_one hu) (lampCostGap B) (by norm_num) (v.moved i)
  · have th := u.tip h₀ hp hu
    have le : 8*budget m a ≤ 23*(18*budget m a) := by linarith only [h₀]
    exact turn_other (B:=B) (fun i => th (.inl i))
      ((sound_heat B.shears n).pos hp).isSelfAdjoint le r.close
  · intro i
    exact ((u.begin h₀ hp hu) (.inr (.inr i))).mono (by linarith only [h₀])

end MIPStar.Connes.Phase3Obstruction.Positive

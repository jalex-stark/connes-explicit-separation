import Deprecated.Connes.Phase3Obstruction.Pace
import Deprecated.Connes.Phase3Obstruction.Fleet

/-! Evaluate the weighted account through one heat block. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 420000
set_option maxRecDepth 12000

variable {d n k h m : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {X Z : CMatrix d} {a q : ℝ} {B : Base d}

theorem payMultiple (hn : n = 150000) (hm : m ≤ 165) (J : Charge d)
    (hJ : ∀ {X}, 0 ≤ X → 0 ≤ J X)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (h : ∀ {Y}, 0 ≤ Y → Y ≤ 1 → Accel.Gap U (512*Real.sqrt (J Y)) Y)
    {c : ℝ} (hc : 1 ≤ c)
    (hf : ∑ i : Fin (n+1), evaluate J (heat U i.val X) ≤ (c*budget m a)^2) :
    Pace U n (c*budget m a) X := by
  rw [show c * budget m a = budget m (c*a) by exact mul_left_comm _ _ _] at hf ⊢
  exact payPace hn hm J hJ (mul_nonneg (by linarith) ha)
    (hx.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha hc) (by norm_num))) hp hu h hf

structure GainInputs (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop where
  pos : 0 ≤ q
  lamp : Pace B.powers n (8*q) Z
  root : Pace B.shears n (6*q) Z
  mid_cost : Pace B.powers n q (mid B n Z)
  moved_cost : ∀ i, Pace B.powers n (3*q) (act (out B i) (Weighted.block B n Z))
  other : B.Other (mid B n Z) (9*(23*(6*q)))
  tests : Passed (Weighted.block B n Z) (q/2) (propagation B)
  start : Passed Z (8*q) (targetTest B)
  self : IsSelfAdjoint (Weighted.block B n Z)
  init : IsSelfAdjoint Z

omit [NeZero d] in
theorem Fleet.moved (u : Fleet B n k q X) (i : Fin 4) :
    (∑ t : Fin (n+1), evaluate (lampPrice B)
      (heat B.powers t.val (act (out B i) X))) ≤ (3*q)^2 := by
  have p := u.here (.inr (.inl i))
  rw [slotMove, factor] at p
  suffices (∑ t : Fin (n+1), evaluate (lampPrice B) (probeAt B n 0 i t X)) ≤ (3*q)^2 by
    simpa only [probeAt,pow_zero,Module.End.mul_apply,Module.End.one_apply] using this
  unfold evaluate
  linarith only [p]

omit [NeZero d] in
theorem Fleet.main (u : Fleet B n k q X) :
    (∑ t : Fin (n+1), evaluate (shearPrice B) (heat B.shears t.val X)) ≤ (6*q)^2 ∧
    (∑ t : Fin (n+1), evaluate (lampPrice B) (heat B.powers t.val X)) ≤ (8*q)^2 ∧
    (∑ t : Fin (n+1), evaluate (lampPrice B) (heat B.powers t.val (mid B n X))) ≤ q^2 := by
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
  refine ⟨m 0 6 (by norm_num [factor]) (by norm_num [factor]),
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
  have r : Pace B.shears n (6*budget m a) Z :=
    payMultiple hn hm (shearPrice B) (shearPositive B) ha hx hp hu (shearLocal B) (by norm_num) f₀
  have t := v.begin h₀ (w.pos hp) (w.le_one hu)
  refine ⟨h₀,
    payMultiple hn hm (lampPrice B) (lampPositive B) ha hx hp hu (lampLocal B) (by norm_num) f₁,r,
    payPace hn hm (lampPrice B) (lampPositive B) ha ((b.hs Z).trans hx) (b.pos hp)
      (b.le_one hu) (lampLocal B) f₂,?_,?_,fun i => t (.inr (.inl i)),?_,
    (w.pos hp).isSelfAdjoint,hp.isSelfAdjoint⟩
  · intro i
    have z := (sound_act (out B i)).mult w
    exact payMultiple (U:=B.powers) (X:=act (out B i) (Weighted.block B n Z)) hn hm
      (lampPrice B) (lampPositive B) ha ((z.hs Z).trans hx) (z.pos hp)
      (z.le_one hu) (lampLocal B) (by norm_num) (v.moved i)
  · have th := u.tip h₀ hp hu
    have le : 8*budget m a ≤ 23*(6*budget m a) := by linarith only [h₀]
    exact turn_other (B:=B) (fun i => th (.inl i))
      ((sound_heat B.shears n).pos hp).isSelfAdjoint le r.close
  · intro i
    exact ((u.begin h₀ hp hu) (.inr (.inr i))).mono (by linarith only [h₀])

#print axioms Fleet.inputs
end MIPStar.Connes.Phase3Obstruction

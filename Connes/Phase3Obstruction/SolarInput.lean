import Connes.Phase3Obstruction.SolarTime

/-! Adapt TangentMove and TangentInput to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Step
open Dawn (lampCost lampCostPos lampCostGap)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Y : CMatrix d}

omit [NeZero d] in
theorem fees (B : Base d) (n : ℕ) (Y : CMatrix d) :
    (∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) Y) =
      4 * ∑ t : Fin (n/2), lampCost B (heat B.powers t.val (blend B Y)) := by
  simp only [Slots.slotMove]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  let J : Charge d := (lampCost B).comp ((heat B.powers t.val).restrictScalars ℝ)
  apply Eq.trans _ (linear B Y J).symm
  simp only [J,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    probeAt,Slots.halfTime,pow_zero,Module.End.mul_apply,Module.End.one_apply]

theorem movedForm (hn : n = 15000) (hp : 0 ≤ Y) (hu : Y ≤ 1) (B : Base d) :
    (4*length B.powers n (blend B Y))^2 ≤
      60*(16*cost B.powers (blend B Y)) +
      4*10649844*(∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) Y) := by
  let X := blend B Y
  let fee (t : ℕ) := lampCost B (heat B.powers t X)
  let f (t : ℕ) := 303*Real.sqrt (fee t)
  let j := n/2-1
  obtain ⟨hx,ux⟩ := cone B hp hu
  have g : Sharp.Fees B.powers X (j+1) f := fun t _ =>
    ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), Dawn.lampCostGap B
      ((sound_heat B.powers t).pos hx) ((sound_heat B.powers t).le_one ux)⟩
  have e (t : ℕ) : (f t)^2 = (303:ℝ)^2 * fee t := by
    have p : 0 ≤ fee t := lampCostPos B ((sound_heat B.powers t).pos hx)
    unfold f; rw [mul_pow,Real.sq_sqrt p]
  have v : (∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) Y) =
      4*∑ t ∈ range (j+1), fee t := by
    rw [fees,←show n/2 = j+1 by unfold j; omega,←Fin.sum_univ_eq_sum_range fee]
  have u := Sharp.spent g
  simp only [e,←mul_sum] at u
  rw [v,show n = (j+1)+(j+1) by unfold j; omega,mul_pow,twice]
  dsimp only [X] at *
  linarith only [u,cost_pos B.powers (heat B.powers (j+1) (blend B Y)),
    sq_nonneg (hsNorm (heat B.powers (j+1) (blend B Y) -
      matrixLazyMarkov B.powers (heat B.powers (j+1) (blend B Y))))]

#print axioms movedForm
end MIPStar.Connes.Phase3Obstruction.Solar.Step

namespace MIPStar.Connes.Phase3Obstruction.Solar.Step
open Tangent (trio)
open Dawn (lampCost lampCostPos lampCostGap)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 970000
set_option maxRecDepth 16000
variable {d n m : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {a b u q t : ℝ}

structure Metered (B : Base d) (n : ℕ) (q a b u : ℝ) (Z : CMatrix d) : Prop where
  base : Day.Metered B n q Z
  left : 0 ≤ a
  right : 0 ≤ b
  extra : 0 ≤ u
  other : B.Other (mid B n Z) (17/6*(27*(11*a))+2*(8*q)) ∧
    disp B.r (mid B n Z) ≤ 2*(8*q)
  lamp : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 24/5*b
  check : Credit.localChecks B n (Weighted.block B n Z) ≤ (3*u)^2
  orders : Orders B (3*u) (Weighted.block B n Z)
  tests : Passed (Weighted.block B n Z) (3*u) (propagation B)
  cap : a^2 + b^2 + u^2 +
    49/16*(∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) (Weighted.block B n Z)) ≤ q^2

theorem step (h : Paid.first B n Z + Paid.last B n (Weighted.block B n Z) + (budget m t)^2 ≤ q^2)
    (hn : n = 15000) (hm : m ≤ 123) (ht : 0 ≤ t) (hq : budget m t ≤ q)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*t) :
    ∃ a b u, Metered B n q a b u Z := by
  have w := sound_block B n
  have y := sound_mid B n
  have hq' := (budget_nonneg m ht).trans hq
  have f : Paid.first B n Z ≤ q^2 :=
    by linarith only [h,Paid.lastPos B n (w.pos hp),sq_nonneg (budget m t)]
  have l : Paid.last B n (Weighted.block B n Z) ≤ q^2 :=
    by linarith only [h,Paid.firstPos B n hp,sq_nonneg (budget m t)]
  obtain ⟨a,b,u,ha,hb,hu',a₀,b₀,l₁,l₂,v,c⟩ := Paid.split hp (w.pos hp) h
  obtain ⟨o,p⟩ := Credit.readChecks (w.pos hp) (w.le_one hu)
    (show 0 ≤ 3*u by positivity) v
  refine ⟨a,b,u,Day.step f l hn (by omega) ht hq hp hu hx,ha,hb,hu',?_,?_,v,o,
    (fun i => p (.inr (.inl i))),c⟩
  · let r := a/tiny (m+1)
    have hr : t ≤ r := (le_div_iff₀' (tiny_pos _)).mpr a₀
    have e : a = budget (m+1) r := by unfold Weighted.budget r;field_simp [(tiny_pos _).ne']
    rw [e] at l₁ ⊢
    have g : Shear.Pace B.shears n (11*budget (m+1) r) Z :=
      Shear.payMultiple hn (by omega) (shearPrice B) (shearPositive B) (ht.trans hr)
        (hx.trans (by linarith)) hp hu (Solar.shearLocal B) (by norm_num) l₁
    have th : Passed (heat B.shears n Z) (8*q) (smallTest B) := by
      have n₁ := (Paid.readFirst hp f).2.1
      rw [Slots.slotTip] at n₁
      have g := sound_track B (0,tipTime n 1)
      have z : Passed (track B (0,tipTime n 1) Z) (8*q) (smallTest B) := by
        apply extras_bound B (g.pos hp) (g.le_one hu) (by positivity)
        linarith only [n₁]
      exact z
    exact trio B (e:=8*q) (fun i => th (.inl i))
      ((sound_heat B.shears n).pos hp).isSelfAdjoint (by positivity) g.close
  · let r := b/tiny (m+1)
    have hr : t ≤ r := (le_div_iff₀' (tiny_pos _)).mpr b₀
    have e : b = budget (m+1) r := by unfold Weighted.budget r;field_simp [(tiny_pos _).ne']
    rw [e] at l₂ ⊢
    exact (Day.light hn (m:=m+1) (by omega) B
      (ht.trans hr) ((y.hs Z).trans (hx.trans (by linarith))) (y.pos hp)
      (y.le_one hu) l₂).close.trans_eq (by ring)

#print axioms step
end MIPStar.Connes.Phase3Obstruction.Solar.Step

import Connes.Phase3Obstruction.CreditEntries

/-! Supply the one-step assumptions of Aggregate.Metered from just
the initial and final charges relevant to that step. -/
namespace MIPStar.Connes.Phase3Obstruction.Credit
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Positive (lampCost lampCostPos lampCostGap)
set_option maxHeartbeats 630000
set_option maxRecDepth 12000
variable {d n m : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {a q t : ℝ}

omit [NeZero d] in
theorem lanes (u : ∀ i : Fin 3, Aggregate.factor (.inl i) * Aggregate.slotPrice B n (.inl i) X ≤ q^2) :
    (∑ t : Fin (n+1), evaluate (shearPrice B) (heat B.shears t.val X)) ≤ (24*q)^2 ∧
    (∑ t : Fin (n+1), evaluate (lampCost B) (heat B.powers t.val X)) ≤ (8*q)^2 ∧
    (∑ t : Fin (n+1), evaluate (lampCost B) (heat B.powers t.val (mid B n X))) ≤ q^2 := by
  have t (i : Fin 3) : Aggregate.factor (.inl i) *
      (∑ j : Fin (n+1), evaluate (Aggregate.lanePrice B i) (Weighted.track B (i,j) X)) ≤ q^2 := by
    have a := u i
    rw [Aggregate.slotLane] at a
    exact a
  have m (i : Fin 3) (c : ℝ) (hc : Aggregate.factor (.inl i) * c^2 = 1)
      (hp : 0 < Aggregate.factor (.inl i)) :
      (∑ j : Fin (n+1), evaluate (Aggregate.lanePrice B i) (Weighted.track B (i,j) X)) ≤ (c*q)^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_pow,← mul_assoc,hc,one_mul]
    exact t i
  refine ⟨m 0 24 (by norm_num [Aggregate.factor]) (by norm_num [Aggregate.factor]),
    m 1 8 (by norm_num [Aggregate.factor]) (by norm_num [Aggregate.factor]),?_⟩
  have p := t 2
  rw [show Aggregate.factor (.inl 2) = 1 by rw [Aggregate.factor, if_neg (by decide : (2:Fin 3) ≠ 0), if_neg (by decide : (2:Fin 3) ≠ 1)],one_mul] at p
  exact p

theorem inputs (u : first B n Z ≤ (budget m a)^2)
    (v : last B n (Weighted.block B n Z) ≤ (budget m a)^2)
    (hn : n = 150000) (hm : m ≤ 165) (ha : 0 ≤ a)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*a) :
    Aggregate.Metered B n (budget m a) Z := by
  have w := sound_block B n
  have b := sound_mid B n
  have h₀ := budget_nonneg m ha
  obtain ⟨u0,u1,u2⟩ := readFirst hp u
  obtain ⟨v0,v1⟩ := readLast (w.pos hp) v
  obtain ⟨s0,s1⟩ := readChecks hp hu h₀ u2
  obtain ⟨t0,t⟩ := readChecks (w.pos hp) (w.le_one hu) h₀ v1
  refine ⟨?_,s0,t0,hp,hu,hn,v0⟩
  obtain ⟨f₀,f₁,f₂⟩ := lanes u0
  have r : Pace B.shears n (24*budget m a) Z :=
    payMultiple hn hm (shearPrice B) (shearPositive B) ha hx hp hu (shearLocal B) (by norm_num) f₀
  refine ⟨h₀,
    payMultiple hn hm (lampCost B) (lampCostPos B) ha hx hp hu (lampCostGap B) (by norm_num) f₁,r,
    payPace hn hm (lampCost B) (lampCostPos B) ha ((b.hs Z).trans hx) (b.pos hp)
      (b.le_one hu) (lampCostGap B) f₂,?_,fun i => t (.inr (.inl i)),?_,
    (w.pos hp).isSelfAdjoint,hp.isSelfAdjoint⟩
  · have th : Passed (heat B.shears n Z) (8*budget m a) (smallTest B) := by
      rw [Aggregate.slotTip] at u1
      have f := sound_track B (0,tipTime n 1)
      have z : Passed (track B (0,tipTime n 1) Z) (8*budget m a) (smallTest B) := by
        apply extras_bound B (f.pos hp) (f.le_one hu) (by positivity)
        linarith only [u1]
      exact z
    exact Aggregate.turnOther (B:=B) (e:=8*budget m a) (fun i => th (.inl i))
      ((sound_heat B.shears n).pos hp).isSelfAdjoint (by positivity) r.close
  · intro i
    exact ((s1) (.inr (.inr i))).mono (by linarith only [h₀])

theorem step (u : first B n Z ≤ q^2) (v : last B n (Weighted.block B n Z) ≤ q^2)
    (hn : n = 150000) (hm : m ≤ 165) (ht : 0 ≤ t) (hq : budget m t ≤ q)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*t) :
    Aggregate.Metered B n q Z := by
  let a := q/tiny m
  have ha : t ≤ a := (le_div_iff₀' (tiny_pos m)).mpr hq
  have e : q = budget m a := by unfold Weighted.budget a; field_simp [(tiny_pos m).ne']
  rw [e] at u v ⊢
  exact inputs u v hn hm (ht.trans ha) hp hu (hx.trans (by linarith))

#print axioms step
end MIPStar.Connes.Phase3Obstruction.Credit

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

end MIPStar.Connes.Phase3Obstruction.Credit

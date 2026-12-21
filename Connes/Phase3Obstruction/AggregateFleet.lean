import Connes.Phase3Obstruction.AggregateTurn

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

def factor : Slot → ℝ
  | .inl j => if j = 0 then 1/576 else if j = 1 then 1/64 else 1
  | .inr (.inl _) => 4/25
  | .inr (.inr j) => if j = 0 then 64 else 1

theorem factorPos (j : Slot) : 0 ≤ factor j := by
  rcases j with (j|j|j)
  · fin_cases j <;> norm_num [factor]
  · norm_num [factor]
  · fin_cases j <;> norm_num [factor]

def lanePrice (B : Base d) (j : Fin 3) : Charge d :=
  if j = 0 then shearPrice B else lampCost B

def halfTime (n : ℕ) (t : Fin (n/2)) : Fin (n+1) := ⟨t.val, by omega⟩

def slotPrice (B : Base d) (n : ℕ) : Slot → Charge d
  | .inl j => ∑ t : Fin (n+1), (lanePrice B j).comp ((track B (j,t)).restrictScalars ℝ)
  | .inr (.inl j) => ∑ t : Fin (n/2),
      (lampCost B).comp ((probeAt B n 0 j (halfTime n t)).restrictScalars ℝ)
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
      ∑ t : Fin (n/2), lampCost B (probeAt B n 0 j (halfTime n t) X) := by
  rw [slotPrice]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply]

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
open Positive (lampCost lampCostGap lampCostPos)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} {X Y : CMatrix d} {q v : ℝ}

variable {B : Base d}

variable [NeZero d]

end

open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 420000
set_option maxRecDepth 12000

variable {d n k h m : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {X Z : CMatrix d} {a q : ℝ} {B : Base d}

end MIPStar.Connes.Phase3Obstruction.Aggregate

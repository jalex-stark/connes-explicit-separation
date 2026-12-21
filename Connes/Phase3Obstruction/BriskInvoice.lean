import Connes.Phase3Obstruction.BriskTip

/-! Evaluate the new panel and shear prices as in CentralRate. -/
namespace MIPStar.Connes.Phase3Obstruction.Brisk
open Model (rateLamp boundLamp pathSmall pathPos potTrack potBlocks probeBudget reduced)
open Central.Exchange (Combo combo)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 580000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L θ : ℝ}

def baseCost (B : Base d) (n : ℕ) (X : CMatrix d) : ℝ :=
  (∑ i : Fin 3, Aggregate.factor (.inl i) * Aggregate.slotPrice B n (.inl i) X) +
    4/25 * (∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) X) +
    Aggregate.slotPrice B n (.inr (.inr 1)) X

theorem sumEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    first B n X + last B n X = baseCost B n X + 2/9 * Credit.localChecks B n X := by
  rw [firstEq,lastEq,baseCost]
  ring

end
end MIPStar.Connes.Phase3Obstruction.Brisk

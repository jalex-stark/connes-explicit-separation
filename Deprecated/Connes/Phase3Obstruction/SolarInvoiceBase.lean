import Deprecated.Connes.Phase3Obstruction.SolarPathBase

/-! Adapt BriskInvoice and NorthInvoice to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Invoice
open Atlas (Prices Fine rateTip boundTip)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Paid (firstEq lastEq)
open North (Twin twin)
open Ledger (Shear Motion load)
open Model (pathPos potTrack potBlocks probeBudget)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L s x y β : ℝ} {p : Prices}

def baseCost (B : Base d) (n : ℕ) (X : CMatrix d) : ℝ :=
  (∑ i : Fin 3, Slots.factor (.inl i) * Slots.slotPrice B n (.inl i) X) +
    49/16 * (∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) X) +
    Slots.slotPrice B n (.inr (.inr 1)) X

omit [NeZero d] in
theorem sumEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    Paid.first B n X + Paid.last B n X = baseCost B n X + 2/9 * Credit.localChecks B n X := by
  rw [firstEq,lastEq,baseCost]
  ring

end
end MIPStar.Connes.Phase3Obstruction.Solar.Invoice

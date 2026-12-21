import Deprecated.Connes.Phase3Obstruction.Tip

/-!
Keep the large formula for the linear functional behind a theorem.
This avoids expanding the full grid while checking compositions.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Weighted Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {X : CMatrix d} (B : Base d)

private theorem lampWitness : ∃ J : Charge d, J = priceLamp B := ⟨_,rfl⟩

def lampCost : Charge d := Classical.choose (lampWitness B)
theorem lampCostEq : lampCost B = priceLamp B := Classical.choose_spec (lampWitness B)

theorem lampCostPos (hp : 0 ≤ X) : 0 ≤ lampCost B X := by
  rw [lampCostEq]
  exact posLamp B hp

theorem lampCostGap [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    Accel.Gap B.powers (512 * Real.sqrt (lampCost B X)) X := by
  rw [lampCostEq]
  exact gapLamp B hp hu

#print axioms lampCostGap
end
end MIPStar.Connes.Phase3Obstruction.Central

import Connes.Phase3Gap.RushSteps
import Connes.Phase3Gap.Fare
import Connes.Phase3Gap.RushBraid

/-! Retain the four independent error bounds through both block lifts. -/
namespace MIPStar.Connes.Phase3Gap.Rise
open Square Crest Braid Cyclic Panels
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

section
open Arch
theorem diag_add (a b : U d) : diag a * diag b = diag (a*b) := by
  simp only [diag,pulse_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

end

section
open Narrow

end

end
end MIPStar.Connes.Phase3Gap.Rise

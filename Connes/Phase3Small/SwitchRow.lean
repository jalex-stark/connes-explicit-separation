import Connes.Phase3Small.BranchResult

/-! Start the second lift at its most accessible row. Transposing two
row coordinates on the column measurements gives exactly the same
rectangles in the old answer labels. -/
namespace MIPStar.Connes.Phase3Small.SwitchRow
open Square Matrix Finset
open Double (Test Slot)
open Win (sign colsign)
open Duo (edge)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

def row := Equiv.swap (0:J) 1
def bitperm := Equiv.swap (1:I) 2

theorem double : ∀ i, row (row i) = i := by decide

variable (s : Aligned p c T δ) (r : p.Centers)

end
end MIPStar.Connes.Phase3Small.SwitchRow

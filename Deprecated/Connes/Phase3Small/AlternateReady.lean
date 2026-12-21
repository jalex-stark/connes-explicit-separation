import Deprecated.Connes.Phase3Small.Shifted
import Deprecated.Connes.Phase3Small.QuillClosed
import Deprecated.Connes.Phase3Small.LarkClosed

/-! Two games whose middle row of direct comparisons is complete.
The games are unchanged. -/
namespace MIPStar.Connes.Phase3Small
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

open Square

def SwitchRow.table (i j : J) : ℕ := if j = 1 ∧ i ≠ 0 then 6 else 2

theorem SwitchRow.enough_cells {p : Frame} (r : p.Centers)
    (h : ∀ i j, SwitchRow.cost r i j = SwitchRow.table i j) : SwitchRow.Fits r := by
  unfold SwitchRow.Fits
  simp only [h]
  decide +kernel

theorem Quill.ready : SwitchRow.Fits Quill.centers :=
  SwitchRow.enough_cells _ (by decide +kernel)
#print axioms Quill.ready
theorem Lark.ready : SwitchRow.Fits Lark.centers :=
  SwitchRow.enough_cells _ (by decide +kernel)
#print axioms Lark.ready
end MIPStar.Connes.Phase3Small

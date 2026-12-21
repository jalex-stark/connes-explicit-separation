import Connes.Phase3Obstruction.LocalAngle

/-!
The remaining tests need much less than the worst section cost in
CarryCharge. Use the measured generator bounds directly in the
comparisons from Weighted.Source.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown ConnesSeven Weighted FiveSharp Accel
variable {d : ℕ} {D X : CMatrix d} {ε L : ℝ} {B : Base d} (h : Raw B D ε)
include h

theorem compareTip : Passed D (12320*ε) (comparison B) := by
  have hp := h.pos
  intro j
  fin_cases j
  · exact h.ra_fix.near.mono (by linarith)
  · exact h.rb_fix.near.mono (by linarith)
  · exact h.turn_d.near.mono (by linarith)
  · exact h.ra_back.near.mono (by linarith)
  · exact h.rb_back.near.mono (by linarith)
  · exact h.back_e.near.mono (by linarith)
  · exact (local_fixed h.basic.ta h.a).near.mono (by linarith)
  · exact (local_fixed h.basic.tb h.b).near.mono (by linarith)
  · exact (local_fixed h.basic.tc h.c).near.mono (by linarith)
  · exact (local_fixed h.basic.te h.e).near.mono (by linarith)
  · exact h.basic.move.near.mono (by linarith)

end MIPStar.Connes.Phase3Obstruction.Central

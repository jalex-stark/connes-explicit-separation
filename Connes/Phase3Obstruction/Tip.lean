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

theorem turn : Passed D (62000*ε) (rotation B) := by
  have hp := h.pos
  intro j
  fin_cases j
  · have ht := h.cycle.near.right B.r⁻¹
    rw [pow_succ,mul_inv_cancel_right,pow_two,one_mul,disp_inv] at ht
    exact ht.mono (by linarith only [hp,h.r])
  · exact h.turn_u.near.mono (by linarith)
  · exact h.back_v.near.mono (by linarith)

theorem propagated : Passed D (62000*ε) (propagation B) := by
  rintro ⟨i,j⟩
  have hc : WeightedNear D (12320*ε) (comparison B j).1 (comparison B j).2 :=
    compareTip h j
  exact (hc.right (suffix B i)).mono (by linarith only [h.basic.suffix_move i,h.pos])

set_option maxHeartbeats 800000 in
theorem target : Passed D (62000*ε) (targetTest B) := by
  have hp := h.pos
  have m : 12288*ε ≤ 62000*ε := by linarith
  intro j
  fin_cases j
  · exact h.basic.order.near.mono m
  · exact h.basic.pow_b.near.mono (by linarith)
  · exact h.basic.pow_c.near.mono (by linarith)
  · exact h.basic.cycle.near.mono m
  · exact h.basic.ra.near.mono m
  · exact h.basic.rb.near.mono m
  · exact h.basic.cd.near.mono m
  · exact h.basic.na.near.mono m
  · exact h.basic.nb.near.mono m
  · exact h.ca.second.mono (by linarith)
  · exact h.ca.first.mono (by linarith)
  · exact h.bc.second.mono (by linarith)
  · exact h.bc.first.mono (by linarith)
  · exact h.basic.tp.near.mono m
  · exact h.basic.up.near.mono m
  · exact h.basic.qp.near.mono m
  · exact h.basic.ta.near.mono m
  · exact h.basic.tb.near.mono m
  · exact h.basic.tc.near.mono m
  · exact h.basic.te.near.mono m
  · exact h.basic.move.near.mono m
  · exact h.basic.za.near.mono m
  · exact h.basic.zb.near.mono (by linarith)
  · exact h.basic.zc.near.mono (by linarith)
  · exact h.basic.zr.near.mono m
  · exact h.basic.bad.near.mono m

theorem extraTests : Passed D (62000*ε) (smallTest B) := by
  rintro (i|j|k)
  · exact turn h i
  · exact propagated h j
  · exact target h k

noncomputable def rateTip (ε L : ℝ) := 84/64 * (2*(62000*ε)^2+8*L)

theorem boundTip (t : Rate D X L) : 1/64 * extras B X ≤ rateTip ε L := by
  have m := extras_le B (X:=X) (b:=2*(62000*ε)^2+8*L)
    (fun j => t (extraTests h j))
  unfold rateTip
  linarith only [m]

#print axioms boundTip
end MIPStar.Connes.Phase3Obstruction.Central

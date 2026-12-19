import Connes.Phase3Obstruction.BriskEntries

/-!
The remaining tests need much less than the worst section cost in
CarryCharge. Use the measured generator bounds directly in the
comparisons from Weighted.Source.
-/
namespace MIPStar.Connes.Phase3Obstruction.Brisk
open AltPort Crown ConnesSeven Weighted FiveSharp Accel
variable {d : ℕ} {D X : CMatrix d} {ε L : ℝ} {B : Base d} (h : Raw B D ε)
include h

theorem suffix_move (j : Fin 5) : disp (suffix B j) D ≤ 2*ε := by
  have hp := h.pos
  fin_cases j
  · exact (disp_one _).le.trans (by linarith)
  · change disp B.r⁻¹ D ≤ _
    rw [disp_inv]; linarith only [hp,h.r]
  · exact h.r.trans (by linarith)
  · exact (disp_mul B.t⁻¹ B.r⁻¹ D).trans (by
      rw [disp_inv,disp_inv]; linarith only [h.t,h.r])
  · exact (disp_mul B.t⁻¹ B.r D).trans (by rw [disp_inv]; linarith only [h.t,h.r])

theorem turn : Passed D (12324*ε) (rotation B) := by
  have hp := h.pos
  intro j
  fin_cases j
  · have ht := h.cycle.near.right B.r⁻¹
    rw [pow_succ,mul_inv_cancel_right,pow_two,one_mul,disp_inv] at ht
    exact ht.mono (by linarith only [hp,h.r])
  · exact h.turn_u.near.mono (by linarith)
  · exact h.back_v.near.mono (by linarith)

theorem propagated : Passed D (12324*ε) (propagation B) := by
  rintro ⟨i,j⟩
  have hc : WeightedNear D (12320*ε) (comparison B j).1 (comparison B j).2 :=
    Central.compareTip h j
  exact (hc.right (suffix B i)).mono (by linarith only [suffix_move h i,h.pos])

theorem zb : Measured D (38*ε) (ck B.z B.b) 1 := by
  have ht := h.za.conj B.y
  rw [ad_ck, ad_one, show ad B.y B.z = B.z by unfold ad Base.z; group] at ht
  exact ht.mono (by linarith only [h.y])

theorem zc : Measured D (40*ε) (ck B.z B.c) 1 := by
  have ht := (zb h).conj B.y
  rw [ad_ck, ad_one, show ad B.y B.z = B.z by unfold ad Base.z; group] at ht
  exact ht.mono (by linarith only [h.y])

set_option maxHeartbeats 800000 in
theorem target : Passed D (12324*ε) (targetTest B) := by
  have hp := h.pos
  have m : 12288*ε ≤ 12324*ε := by linarith
  intro j
  fin_cases j
  · exact h.basic.order.near.mono m
  · exact (h.orders 1).mono (by linarith)
  · exact (h.orders 2).mono (by linarith)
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
  · exact (zb h).near.mono (by linarith)
  · exact (zc h).near.mono (by linarith)
  · exact h.basic.zr.near.mono m
  · exact h.basic.bad.near.mono m

theorem extraTests : Passed D (12324*ε) (smallTest B) := by
  rintro (i|j|k)
  · exact turn h i
  · exact propagated h j
  · exact target h k

noncomputable def rateTip (ε L : ℝ) := 84/64 * (2*(12324*ε)^2+8*L)

theorem boundTip (t : Rate D X L) : 1/64 * extras B X ≤ rateTip ε L := by
  have m := extras_le B (X:=X) (b:=2*(12324*ε)^2+8*L)
    (fun j => t (extraTests h j))
  unfold rateTip
  linarith only [m]

#print axioms boundTip
end MIPStar.Connes.Phase3Obstruction.Brisk

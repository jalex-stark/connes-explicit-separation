import Connes.Phase3Obstruction.AtlasRate

/-! Use a separate bound from Basic in the extra tests. In the proof
of BriskTip the secondary relations involving the two nonflat
commutator orientations are all bounded by 698 times the Raw scale. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open AltPort Crown ConnesSeven Weighted FiveSharp Accel
variable {d : ℕ} {D X : CMatrix d} {ε β L : ℝ} {B : Base d} (h : Raw B D ε) (b : Basic B D β)
include h b

theorem compareTip : Passed D (β+694*ε) (comparison B) := by
  have hp := h.pos
  have hb : 0 ≤ β := (disp_pos _ _).trans b.a
  intro j
  fin_cases j
  · exact h.ra_fix.near.mono (by linarith)
  · exact h.rb_fix.near.mono (by linarith)
  · exact h.turn_d.near.mono (by linarith)
  · exact h.ra_back.near.mono (by linarith)
  · exact h.rb_back.near.mono (by linarith)
  · exact h.back_e.near.mono (by linarith)
  · exact (local_fixed b.ta h.a).near.mono (by linarith)
  · exact (local_fixed b.tb h.b).near.mono (by linarith)
  · exact (local_fixed b.tc h.c).near.mono (by linarith)
  · exact (local_fixed b.te h.e).near.mono (by linarith)
  · exact b.move.near.mono (by linarith)

theorem turn : Passed D (β+698*ε) (rotation B) := by
  have hp := h.pos
  have hb : 0 ≤ β := (disp_pos _ _).trans b.a
  intro j
  fin_cases j
  · have ht := h.cycle.near.right B.r⁻¹
    rw [pow_succ,mul_inv_cancel_right,pow_two,one_mul,disp_inv] at ht
    exact ht.mono (by linarith only [hp,h.r,hb])
  · exact h.turn_u.near.mono (by linarith)
  · exact h.back_v.near.mono (by linarith)

theorem propagated : Passed D (β+698*ε) (propagation B) := by
  rintro ⟨i,j⟩
  have hc : WeightedNear D (β+694*ε) (comparison B j).1 (comparison B j).2 :=
    compareTip h b j
  exact (hc.right (suffix B i)).mono (by linarith only [Brisk.suffix_move h i,h.pos])

set_option maxHeartbeats 800000 in
theorem target : Passed D (β+698*ε) (targetTest B) := by
  have hp := h.pos
  have hb : 0 ≤ β := (disp_pos _ _).trans b.a
  have m : β ≤ β+698*ε := by linarith
  intro j
  fin_cases j
  · exact b.order.near.mono m
  · exact (h.orders 1).mono (by linarith)
  · exact (h.orders 2).mono (by linarith)
  · exact b.cycle.near.mono m
  · exact b.ra.near.mono m
  · exact b.rb.near.mono m
  · exact b.cd.near.mono m
  · exact b.na.near.mono m
  · exact b.nb.near.mono m
  · exact h.ca.second.mono (by linarith)
  · exact h.ca.first.mono (by linarith)
  · exact h.bc.second.mono (by linarith)
  · exact h.bc.first.mono (by linarith)
  · exact b.tp.near.mono m
  · exact b.up.near.mono m
  · exact b.qp.near.mono m
  · exact b.ta.near.mono m
  · exact b.tb.near.mono m
  · exact b.tc.near.mono m
  · exact b.te.near.mono m
  · exact b.move.near.mono m
  · exact b.za.near.mono m
  · exact (Brisk.zb h).near.mono (by linarith)
  · exact (Brisk.zc h).near.mono (by linarith)
  · exact b.zr.near.mono m
  · exact b.bad.near.mono m

theorem extraTests : Passed D (β+698*ε) (smallTest B) := by
  rintro (i|j|k)
  · exact turn h b i
  · exact propagated h b j
  · exact target h b k

noncomputable def rateTip (ε β L : ℝ) := 84/64 * (2*(β+698*ε)^2+8*L)

theorem boundTip (t : Rate D X L) : 1/64 * extras B X ≤ rateTip ε β L := by
  have m := extras_le B (X:=X) (b:=2*(β+698*ε)^2+8*L)
    (fun j => t (extraTests h b j))
  unfold rateTip
  linarith only [m]

#print axioms boundTip
end MIPStar.Connes.Phase3Obstruction.Atlas

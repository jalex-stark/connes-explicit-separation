module

public import Connes.Weighted.Lamps
public import Connes.Weighted.Walk
public import Connes.Weighted.Tests

@[expose] public section
/-! All finite tests on the original right weight. The source includes
the order-19 shifts, weighted SOS endpoints, the compression formulas
with their suffixes and the final signed relations. -/

namespace MIPStar.Connes.Weighted.Basic

open ThomGame.Analysis ConnesSeven Crown FiveSharp

variable {d : ℕ} {D : CMatrix d} {B : Base d} {ε : ℝ} (h : Basic B D ε)
include h

theorem shift : Passed D (2^34*ε) (shiftTest B) := by
  rintro ⟨a,b,t,n,i,j,k⟩
  have u := h.local19 a b
  have ht : 2^19 * (16384*ε) ≤ 2^34 * ε := by linarith only [h.pos]
  fin_cases t
  · exact (u.powers n i j k).1.mono ht
  · exact (u.powers n i j k).2.mono ht
  · exact (u.inverse_powers n i j k).1.mono ht
  · exact (u.inverse_powers n i j k).2.mono ht

theorem turn : Passed D (2^34*ε) (rotation B) := by
  have hp := h.pos
  intro j
  fin_cases j
  · have ht := h.cycle.near.right B.r⁻¹
    rw [pow_succ, mul_inv_cancel_right, pow_two, one_mul, disp_inv] at ht
    exact ht.mono (by linarith only [hp,h.r])
  · exact h.turn_u.near.mono (by linarith)
  · exact h.back_v.near.mono (by linarith)

theorem compare : Passed D (64*ε) (comparison B) := by
  have hp := h.pos
  intro j
  fin_cases j
  · exact h.ra_fix.near.mono (by linarith)
  · exact h.rb_fix.near.mono (by linarith)
  · exact h.turn_d.near.mono (by linarith)
  · exact h.ra_back.near.mono (by linarith)
  · exact h.rb_back.near.mono (by linarith)
  · exact h.back_e.near.mono (by linarith)
  · exact (local_fixed h.ta h.a).near.mono (by linarith)
  · exact (local_fixed h.tb h.b).near.mono (by linarith)
  · exact (local_fixed h.tc h.c).near.mono (by linarith)
  · exact (local_fixed h.te h.e).near.mono (by linarith)
  · exact h.move.near.mono (by linarith)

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

theorem propagated : Passed D (2^34*ε) (propagation B) := by
  rintro ⟨i,j⟩
  have hc : WeightedNear D (64*ε) (comparison B j).1 (comparison B j).2 := h.compare j
  exact (hc.right (suffix B i)).mono (by linarith only [h.suffix_move i, h.pos])

theorem zb : Measured D (3*ε) (ck B.z B.b) 1 := by
  have ht := h.za.conj B.y
  rw [ad_ck, ad_one, show ad B.y B.z = B.z by unfold ad Base.z; group] at ht
  exact ht.mono (by linarith only [h.y])

theorem zc : Measured D (5*ε) (ck B.z B.c) 1 := by
  have ht := h.zb.conj B.y
  rw [ad_ck, ad_one, show ad B.y B.z = B.z by unfold ad Base.z; group] at ht
  exact ht.mono (by linarith only [h.y])

set_option maxHeartbeats 800000 in
theorem target : Passed D (2^34*ε) (targetTest B) := by
  have hp := h.pos
  have m : ε ≤ 2^34*ε := by linarith
  intro j
  fin_cases j
  · exact h.order.near.mono m
  · exact h.pow_b.near.mono (by linarith)
  · exact h.pow_c.near.mono (by linarith)
  · exact h.cycle.near.mono m
  · exact h.ra.near.mono m
  · exact h.rb.near.mono m
  · exact h.cd.near.mono m
  · exact h.na.near.mono m
  · exact h.nb.near.mono m
  · exact h.ca.second.near.mono (by linarith)
  · exact h.ca.first.near.mono (by linarith)
  · exact h.bc.second.near.mono (by linarith)
  · exact h.bc.first.near.mono (by linarith)
  · exact h.tp.near.mono m
  · exact h.up.near.mono m
  · exact h.qp.near.mono m
  · exact h.ta.near.mono m
  · exact h.tb.near.mono m
  · exact h.tc.near.mono m
  · exact h.te.near.mono m
  · exact h.move.near.mono m
  · exact h.za.near.mono m
  · exact h.zb.near.mono (by linarith)
  · exact h.zc.near.mono (by linarith)
  · exact h.zr.near.mono m
  · exact h.bad.near.mono m

theorem tested : Tested B D (2^34*ε) :=
  ⟨fun i => (h.endpoint_errors i).mono (by linarith only [h.pos]),
    h.shift,h.turn,h.propagated,h.target⟩

#print axioms tested

end MIPStar.Connes.Weighted.Basic

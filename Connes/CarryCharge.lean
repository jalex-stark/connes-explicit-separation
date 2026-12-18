module

public import Connes.CarryWalk
public import Connes.CarryShear
public import Connes.HingeExtract

@[expose] public section
/-! Bound all observations at the smaller uniform tolerance. -/
namespace MIPStar.Connes.Carry
open ThomGame.Analysis Crown ConnesSeven Weighted FiveSharp Accel
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d} (h : Raw B D ε)
include h

theorem shiftTestBound : Passed D (1524000*ε) (shiftTest B) := by
  rintro ⟨a,b,t,n,i,j,k⟩
  have u := h.section_data a b
  fin_cases t
  · exact (powers u n i j k).1.mono (by linarith only [h.pos])
  · exact (powers u n i j k).2.mono (by linarith only [h.pos])
  · exact (inverse u n i j k).1.mono (by linarith only [h.pos])
  · exact (inverse u n i j k).2.mono (by linarith only [h.pos])

theorem turn : Passed D (1524000*ε) (rotation B) := by
  have hp := h.pos
  intro j
  fin_cases j
  · have ht := h.cycle.near.right B.r⁻¹
    rw [pow_succ,mul_inv_cancel_right,pow_two,one_mul,disp_inv] at ht
    exact ht.mono (by linarith only [hp,h.r])
  · exact h.turn_u.near.mono (by linarith)
  · exact h.back_v.near.mono (by linarith)

theorem propagated : Passed D (1524000*ε) (propagation B) := by
  rintro ⟨i,j⟩
  have hc : WeightedNear D (64*(12288*ε)) (comparison B j).1 (comparison B j).2 :=
    h.basic.compare j
  exact (hc.right (suffix B i)).mono (by linarith only [h.basic.suffix_move i,h.pos])

set_option maxHeartbeats 800000 in
theorem target : Passed D (1524000*ε) (targetTest B) := by
  have hp := h.pos
  have m : 12288*ε ≤ 1524000*ε := by linarith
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

theorem tested : Tested B D (1524000*ε) :=
  ⟨endpoint_errors h,shiftTestBound h,turn h,propagated h,target h⟩

#print axioms tested

omit h in
/-- Weighted observations over all 45 cycles consume at most 74 squared-error bits. -/
theorem price [NeZero d] {θ : ℝ} (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) :
    Hinge.total B (2^18) 45 (D^2) ≤ 2^74 * θ^2 := by
  apply (Hinge.total_bound (tested u) hd u.moveG _ _).trans
  have t := u.bill_bound (2^18)
  unfold Hinge.single
  rw [Nat.cast_pow,Nat.cast_ofNat] at t
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [t,sq_nonneg θ]

#print axioms price
end MIPStar.Connes.Carry

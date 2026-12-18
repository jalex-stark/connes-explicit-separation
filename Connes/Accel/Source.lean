module

public import Connes.Accel.Pairs
public import Connes.Accel.Powers
public import Connes.Accel.Walk

@[expose] public section
/-! A single tolerance for every test after decoding, measured in
multiples of the original generator displacement. -/
namespace MIPStar.Connes.Accel.Raw
open ThomGame.Analysis Crown ConnesSeven Weighted FiveSharp

variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d} (h : Raw B D ε)
include h

theorem orders (i : Fin 5) : WeightedNear D (300*ε) ((B.H i)^19) 1 := by
  have hp := h.pos
  have b : WeightedNear D (296*ε) (B.b^19) 1 := by
    rw [Base.b,← ad_pow]
    exact (ad_move h.order.near B.y).mono (by linarith only [h.y])
  have c : WeightedNear D (298*ε) (B.c^19) 1 := by
    rw [Base.c,← ad_pow]
    exact (ad_move b B.y).mono (by linarith only [h.y])
  fin_cases i
  · exact h.order.near.mono (by linarith)
  · exact b.mono (by linarith)
  · exact c.mono (by linarith)
  · change WeightedNear D _ (B.d1^19) 1
    rw [Base.d1,← ad_pow]
    exact (ad_move c B.r).mono (by linarith only [h.r])
  · change WeightedNear D _ (B.e^19) 1
    rw [Base.e,← ad_pow]
    exact (ad_move c B.r⁻¹).mono (by rw [disp_inv]; linarith only [h.r])

theorem section_data (i j : Fin 5) : Section D ε (B.H i) (B.H j) :=
  ⟨h.moveH i,h.moveH j,h.orders i,h.orders j,(h.pairs i j).first,(h.pairs i j).second⟩

theorem shift : Passed D (10500000*ε) (shiftTest B) := by
  rintro ⟨a,b,t,n,i,j,k⟩
  have u := h.section_data a b
  fin_cases t
  · exact (u.powers n i j k).1
  · exact (u.powers n i j k).2
  · exact (u.inverse_powers n i j k).1
  · exact (u.inverse_powers n i j k).2

theorem turn : Passed D (10500000*ε) (rotation B) := by
  have hp := h.pos
  intro j
  fin_cases j
  · have ht := h.cycle.near.right B.r⁻¹
    rw [pow_succ,mul_inv_cancel_right,pow_two,one_mul,disp_inv] at ht
    exact ht.mono (by linarith only [hp,h.r])
  · exact h.turn_u.near.mono (by linarith)
  · exact h.back_v.near.mono (by linarith)

theorem propagated : Passed D (10500000*ε) (propagation B) := by
  rintro ⟨i,j⟩
  have hc : WeightedNear D (64*(12288*ε)) (comparison B j).1 (comparison B j).2 :=
    h.basic.compare j
  exact (hc.right (suffix B i)).mono (by linarith only [h.basic.suffix_move i,h.pos])

set_option maxHeartbeats 800000 in
theorem target : Passed D (10500000*ε) (targetTest B) := by
  have hp := h.pos
  have m : 12288*ε ≤ 10500000*ε := by linarith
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

theorem tested : Tested B D (10500000*ε) :=
  ⟨fun i => (h.endpoint_errors i).mono (by linarith only [h.pos]),
    h.shift,h.turn,h.propagated,h.target⟩

#print axioms tested

end MIPStar.Connes.Accel.Raw

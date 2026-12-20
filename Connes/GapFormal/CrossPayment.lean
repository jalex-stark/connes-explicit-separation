import Connes.GapFormal.Feedback

/-! Dinur/paper/costdirect.tex eq:payboth and costreuse.tex sec:reuse.
Use the reserved failure price and the feedback estimate on the same
measured ledger. The line and pilot proportions are fixed exactly. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Signal.Allocation Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1200000

namespace Reserve.Valid

variable {r : Reserve} {t : Tariff} {q η R E : ℝ} (h : r.Valid t q η) (e : Ledger)
include h

/-- Pay for the transcript using the last claim and the prefix comparisons (eq:payboth). -/
lemma transcript (g : e.Transcript t R E) :
    R^2 ≤ r.d*(lastCost (r:=r) (η:=η) (q:=q) e+η*q*W.C*e.C) := by
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := t.pos
  have he := e.pos.2.2.2.2.1
  refine feedback_cost (h.last_nn e)
    (mul_nonneg (mul_pos (mul_pos h.rate h.hp) W.positive.2.2.2.2.1).le he)
    (mul_nonneg hc he) g.error h.split.1 h.split.2 h.positive h.first h.second
    (h.last e) ?_ g.cover g.returnBound
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.correction he

/-- Include the full cross comparison in the reserved success cost (eq:payboth). -/
theorem success (g : e.Transcript t R E) :
    (2*R+√(t.TB*e.B))^2/r.β ≤
      lastCost (r:=r) (η:=η) (q:=q) e+η*q*W.C*e.C+η*q*W.B*e.B := by
  have hc := mul_nonneg (mul_pos (mul_pos h.rate h.hp) W.positive.2.2.2.2.1).le
    e.pos.2.2.2.2.1
  have hb := mul_pos (mul_pos h.rate h.hp) W.positive.2.2.2.2.2.1
  have hz := mul_nonneg hb.le e.pos.2.2.2.2.2
  have ht := t.pos.2.2.2.2.2.2.2
  have he := h.transcript e g
  have ha := add_nonneg (h.last_nn e) hc
  apply (div_le_iff₀' h.full.price).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right h.cross (add_nonneg ha hz))
  have hd := h.paid
  exact scaled_add (by positivity) (div_nonneg ht hb.le) ha hz
    (by rw [mul_pow]; linarith only [he]) (cost_root ht hb e.pos.2.2.2.2.2)

/-- Charge the mixed failure and transcript success together to the measured allowance
(eq:payboth). -/
theorem measured (g : e.Transcript t R E) :
    2*t.T*e.mixed/r.α + (2*R+√(t.TB*e.B))^2/r.β ≤ η*e.measured q := by
  have ha := mul_le_mul_of_nonneg_right h.failure e.mixed_nn
  rw [div_mul_eq_mul_div] at ha
  have hb := h.success e g
  have hp := mul_le_mul_of_nonneg_right h.p e.pos.1
  have hj := mul_le_mul_of_nonneg_right h.j e.pos.2.1
  have hi := mul_le_mul_of_nonneg_right h.i e.pos.2.2.1
  unfold lastCost Ledger.rest at hb
  unfold Ledger.mixed Ledger.rest at ha ⊢
  unfold Ledger.measured
  linarith only [ha,hb,hp,hj,hi]

end Reserve.Valid
#print axioms Reserve.Valid.transcript
#print axioms Reserve.Valid.success
#print axioms Reserve.Valid.measured
end MIPStar.GapFormal.ScalePrice

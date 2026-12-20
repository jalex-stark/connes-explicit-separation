import Connes.GapFormal.Endpoint

/-! Dinur/paper/costterminal.tex, eq:checkprice. At each endpoint, Cauchy
bounds the last claim and the prefix check on orthogonal coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Allocation
open Moving Real
set_option maxHeartbeats 1200000

namespace Inputs
variable (e : Inputs) {w : Weights} (z : Bool) (h : w.Checked)
include h

/-- Charge the two measured endpoint errors to the transcript (eq:checkprice). -/
private lemma ordinary :
    factor^2*((e.lastMeasured w)^2 + e.prefixMeasured w) ≤ w.θ z*e.transcript w z := by
  have t := h.both z
  have he := three_roots linePrice feedback t.y t.o t.a e.r (e.mix_nn w e.r) e.a
  have hr := mul_le_mul_of_nonneg_left he (sq_nonneg factor)
  have hm := mul_le_mul_of_nonneg_right t.last
    (add_nonneg (add_nonneg (mul_nonneg t.y.le e.r)
      (mul_nonneg t.o.le (e.mix_nn w e.r))) (mul_nonneg t.a.le e.a))
  have hx := mul_le_mul_of_nonneg_right t.prefixPrice e.c
  unfold lastMeasured prefixMeasured transcript high
  linarith only [hr,hm,hx]

/-- Charge the changes of both endpoints to the movement term (eq:checkprice). -/
private lemma changed :
    factor^2*((e.lastChange w)^2+(e.prefixChange)^2) ≤ w.θv*e.movement w := by
  have he := two_roots lineChange feedback h.restPos h.extraPos e.hl (e.change_nn h)
  have hr := mul_le_mul_of_nonneg_left he (sq_nonneg factor)
  have hm := mul_le_mul_of_nonneg_right h.vLine
    (add_nonneg (mul_nonneg h.restPos.le e.hl) (mul_nonneg h.extraPos.le (e.change_nn h)))
  have hx : w.θv*w.fullShare = (factor*fullChange)^2 := mul_div_cancel₀ _ h.splitPos.ne'
  unfold lastChange prefixChange movement
  rw [mul_pow fullChange,sq_sqrt e.hf]
  linarith only [hr,hm,congrArg (fun r => r*e.full) hx]

/-- A single simultaneous estimate, including the raised P price in the transcript contribution
only (eq:checkprice). -/
theorem initial_split : Split (e.initial w) (w.θ z*e.transcript w z) (w.θv*e.movement w) := by
  have hu : 0 ≤ e.lastMeasured w := by unfold lastMeasured linePrice feedback; positivity
  have hv : 0 ≤ e.lastChange w := by unfold lastChange lineChange feedback; positivity
  have hf : 0 ≤ e.prefixChange := by unfold prefixChange fullChange; positivity
  have hc : 0 ≤ e.prefixMeasured w :=
    mul_nonneg (mul_nonneg (by norm_num) h.bc.le) e.c
  have h₁ : Split (e.last w) ((e.lastMeasured w)^2) ((e.lastChange w)^2) := by
    unfold last
    refine ⟨add_nonneg hu hv,sq_nonneg _,sq_nonneg _,?_⟩
    rw [sqrt_sq hu,sqrt_sq hv]
  have h₂ : Split (e.consistency w) (e.prefixMeasured w) ((e.prefixChange)^2) := by
    unfold consistency
    refine ⟨add_nonneg (sqrt_nonneg _) hf,hc,sq_nonneg _,?_⟩
    rw [sqrt_sq hf]
  exact ((h₁.norm h₂).scale (show 0 ≤ factor by norm_num [factor])).increase
    (e.ordinary z h) (e.changed h)

#print axioms initial_split
end Inputs
end MIPStar.GapFormal.Signal.Allocation

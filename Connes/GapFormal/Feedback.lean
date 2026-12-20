import Connes.GapFormal.DirectS

/-! Dinur/paper/costdirect.tex eq:payboth. Separate the correction
root from the transcript root by an exact quadratic certificate. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Signal.Allocation Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1200000

variable {a b u v l d x y z U R E : ℝ}

/-- Price a scaled square root against a positive budget coefficient (eq:payboth). -/
lemma cost_root (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x) :
    (√(a*x))^2 ≤ a/b*(b*x) := by
  rw [sq_sqrt (mul_nonneg ha hx),← mul_assoc,div_mul_cancel₀ _ hb.ne']

/-- Split the squared correction cost between the initial error and feedback (eq:payboth). -/
private lemma correction_cost (he : 0 ≤ E) (hz : 0 ≤ z) (hl : 0 < l) (hu : l < 1)
    (h : E ≤ √z+v*R) : E^2 ≤ z/(1-l)+v^2/l*R^2 := by
  have ht := sub_pos.mpr hu
  have h₁ : (√z)^2 ≤ (1-l)*(z/(1-l)) := by
    rw [sq_sqrt hz,mul_div_cancel₀ _ ht.ne']
  have h₂ : (v*R)^2 ≤ l*(v^2/l*R^2) := by
    rw [mul_pow,← mul_assoc,mul_div_cancel₀ _ hl.ne']
  have e := scaled_add ht.le hl.le (by positivity) (by positivity) h₁ h₂
  rw [sub_add_cancel,one_mul] at e
  exact (pow_le_pow_left₀ he h 2).trans e

/-- No division by a possibly zero radius, and no choice of an interior versus boundary minimizer
in the proof for a strategy (eq:payboth). -/
theorem feedback_cost (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 ≤ E)
    (hl : 0 < l) (hu : l < 1) (hp : v^2 < l)
    (ha : a ≤ d*(1-v^2/l)) (hb : u/(1-l) ≤ d*(1-v^2/l))
    (h₁ : U^2 ≤ a*x) (h₂ : z ≤ u*y)
    (h₃ : R^2 ≤ U^2+E^2) (h₄ : E ≤ √z+v*R) : R^2 ≤ d*(x+y) := by
  have h₅ := correction_cost he hz hl hu h₄
  have h₆ := div_le_div_of_nonneg_right h₂ (sub_nonneg.mpr hu.le)
  rw [mul_div_right_comm] at h₆
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ((div_lt_one hl).mpr hp))
  linarith only [h₁,h₃,h₅,h₆,mul_le_mul_of_nonneg_right ha hx,
    mul_le_mul_of_nonneg_right hb hy]

namespace Reserve.Valid
variable {r : Reserve} {t : Tariff} {q η : ℝ} (h : r.Valid t q η) (e : Ledger)
include h

/-- Reserved measured cost for the three last-claim terms (eq:payboth). -/
def lastCost := r.e*e.P + r.h*e.rest + η*q*W.A*e.A

/-- The last-claim reservation is nonnegative (eq:payboth). -/
lemma last_nn : 0 ≤ lastCost (r:=r) (η:=η) (q:=q) e := by
  have hA := W.positive.2.2.2.1
  exact add_nonneg (add_nonneg (mul_nonneg h.line.le e.pos.1) (mul_nonneg h.pair.le e.rest_nn))
    (mul_nonneg (mul_pos (mul_pos h.rate h.hp) hA).le e.pos.2.2.2.1)

/-- Pay the square of the last-claim bound from its reservation (eq:payboth). -/
theorem last : (e.last t)^2 ≤ r.a*lastCost (r:=r) (η:=η) (q:=q) e := by
  obtain ⟨_,_,_,hd,hj,_⟩ := t.pos
  have hA := mul_pos (mul_pos h.rate h.hp) W.positive.2.2.2.1
  have he := scaled_add (div_nonneg hd h.line.le) (div_nonneg hj h.pair.le)
    (mul_nonneg h.line.le e.pos.1) (mul_nonneg h.pair.le e.rest_nn)
    (cost_root hd h.line e.pos.1) (cost_root hj h.pair e.rest_nn)
  have hx := add_nonneg (div_nonneg hd h.line.le) (div_nonneg hj h.pair.le)
  have hy := add_nonneg (mul_nonneg h.line.le e.pos.1) (mul_nonneg h.pair.le e.rest_nn)
  exact (scaled_add hx (div_nonneg (sq_nonneg _) hA.le) hy
    (mul_nonneg hA.le e.pos.2.2.2.1) he (scale_root t.ar hA e.pos.2.2.2.1)).trans
      (mul_le_mul_of_nonneg_right h.endpoint (h.last_nn e))

end Reserve.Valid

#print axioms feedback_cost
#print axioms Reserve.Valid.last
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.Menu
import Connes.GapFormal.ThreeEvents
import Connes.GapFormal.TwoBudgets

/-! Dinur/paper/costdirect.tex eq:directS, eq:Efull and eq:payboth.
All budgets are expressed after division by the trial price y. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Signal.Allocation Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1200000

section

namespace W

/-- Scale Price coefficient for the two-line test. -/
def P₀ : ℝ := 1136831981/99907813
/-- Scale Price coefficient for the line and batch test. -/
def B₀ : ℝ := 13056889/1637833
/-- Squared P price across both orientations. -/
def wp := 2*P₀^2
/-- Squared J price across both orientations. -/
def wj := 2*B₀^2
/-- Weight of the pilot induced by the P and J prices. -/
def wi := B₀^4/(2*P₀^2)
/-- Combined weight of the two tests and the pilot. -/
def totalMix := wp+wj+wi
/-- Independent non-full mass assigned to one orientation. -/
def mixedShare := (1-ν .full)/2
/-- Coefficient for the common event estimate. -/
def γ : ℝ := 5111769/5242880
/-- Upper bound for the accumulated root error in the transcript. -/
def feedback : ℝ := 310049/5000000

/-- The three positive mixed weights factor as the probabilities of two independent style choices. -/
theorem mixWeights : 0 < wp ∧ 0 < wj ∧ 0 < wi ∧ 0 < u ∧ u < 1 ∧
    wp = u^2*totalMix ∧ wj = 2*u*(1-u)*totalMix ∧ wi = (1-u)^2*totalMix := by
  norm_num [wp,wj,wi,P₀,B₀,totalMix,u]

/-- Normalize both mixed orientations and verify the accumulated feedback allowance. -/
theorem shares : 2*mixedShare+ν .full = 1 ∧ 0 < γ ∧ 0 ≤ feedback ∧
    18*(56/262144) ≤ feedback^2 := by
  norm_num [mixedShare,γ,feedback,ν,F,ind,both]
end W

/-- Squared costs k times loss plus D on active roles, just D on the pilot. -/
structure Ledger where
  P : ℝ
  J : ℝ
  I : ℝ
  A : ℝ
  C : ℝ
  B : ℝ
  pos : 0 ≤ P ∧ 0 ≤ J ∧ 0 ≤ I ∧ 0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ B

/-- Endpoint coefficients remaining after the two local optimizations. -/
structure Tariff where
  k : ℝ
  c : ℝ
  T : ℝ
  dp : ℝ
  dj : ℝ
  ar : ℝ
  TC : ℝ
  TB : ℝ
  pos : 0 < k ∧ 0 ≤ c ∧ 0 < T ∧ 0 ≤ dp ∧ 0 ≤ dj ∧ 0 ≤ ar ∧ 0 ≤ TC ∧ 0 ≤ TB

namespace Ledger
variable (e : Ledger)

/-- Part of the measured cost carried by the mixed and pilot tests. -/
def rest := W.wj*e.J + W.wi*e.I
/-- Measured price of the whole line and batch mixture. -/
def mixed := W.wp*e.P + e.rest
/-- Three root contributions to the last-claim discrepancy. -/
def last (t : Tariff) := √(t.dp*e.P)+√(t.dj*e.rest)+t.ar*√e.A

/-- Measured part of eq:directS, with the pilot preserved under inspection. -/
def measured (q : ℝ) :=
  q*(W.P*e.P + W.J*e.J + W.A*e.A + W.C*e.C + W.B*e.B)+W.I*e.I

/-- The mixed and pilot contribution is nonnegative. -/
lemma rest_nn : 0 ≤ e.rest :=
  add_nonneg (mul_nonneg W.mixWeights.2.1.le e.pos.2.1)
    (mul_nonneg W.mixWeights.2.2.1.le e.pos.2.2.1)

/-- The measured mixture cost is nonnegative. -/
lemma mixed_nn : 0 ≤ e.mixed :=
  add_nonneg (mul_nonneg W.mixWeights.1.le e.pos.1) e.rest_nn

/-- E is the correction root and R the combined transcript radius. -/
structure Transcript (t : Tariff) (R E : ℝ) : Prop where
  root : 0 ≤ R
  error : 0 ≤ E
  cover : R^2 ≤ (e.last t)^2+E^2
  returnBound : E ≤ √(t.TC*e.C)+W.feedback*R

end Ledger

/-- Rational reservations for the two failure events and one success event.
Parameter λ implements the minimization in eq:payboth by a single use of Young. -/
structure Reserve where
  b : ℝ
  α : ℝ
  β : ℝ
  z : ℝ
  e : ℝ
  h : ℝ
  a : ℝ
  u : ℝ
  l : ℝ
  d : ℝ

/-- The two tests from sec:reuse and the reduced last-claim costs. -/
structure Reserve.Valid (r : Reserve) (t : Tariff) (q η : ℝ) : Prop where
  hp : 0 < q
  rate : 0 < η
  center : 0 < r.b
  mixed : EventPrice r.b W.γ W.mixedShare t.c r.α
  full : EventPrice r.b W.γ (W.ν .full) 0 r.β
  ind : (r.b+W.γ)*(628/1000) ≤ η*W.ind
  line : 0 < r.e
  pair : 0 < r.h
  failure : 2*t.T/r.α ≤ r.z
  p : r.e + r.z*W.wp ≤ η*q*W.P
  j : (r.h+r.z)*W.wj ≤ η*q*W.J
  i : (r.h+r.z)*W.wi ≤ η*W.I
  endpoint : t.dp/r.e + t.dj/r.h + t.ar^2/(η*q*W.A) ≤ r.a
  correction : t.TC ≤ r.u*(η*q*W.C)
  split : 0 < r.l ∧ r.l < 1
  paid : 0 ≤ r.d
  first : r.a ≤ r.d*(1-W.feedback^2/r.l)
  second : r.u/(1-r.l) ≤ r.d*(1-W.feedback^2/r.l)
  positive : W.feedback^2 < r.l
  cross : 4*r.d+t.TB/(η*q*W.B) ≤ r.β

end

/-! Dinur/paper/costdirect.tex eq:payboth. Separate the correction
root from the transcript root by an exact quadratic certificate. -/
section
variable {a b u v l d x y z U R E : ℝ}

/-- Price a scaled square root against a positive budget coefficient. -/
lemma cost_root (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x) :
    (√(a*x))^2 ≤ a/b*(b*x) := by
  rw [sq_sqrt (mul_nonneg ha hx),← mul_assoc,div_mul_cancel₀ _ hb.ne']

/-- Split the squared correction cost between the initial error and feedback. -/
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
in the proof for a strategy. -/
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

/-- Reserved measured cost for the three last-claim terms. -/
def lastCost := r.e*e.P + r.h*e.rest + η*q*W.A*e.A

/-- The last-claim reservation is nonnegative. -/
lemma last_nn : 0 ≤ lastCost (r:=r) (η:=η) (q:=q) e := by
  have hA := W.positive.2.2.2.1
  exact add_nonneg (add_nonneg (mul_nonneg h.line.le e.pos.1) (mul_nonneg h.pair.le e.rest_nn))
    (mul_nonneg (mul_pos (mul_pos h.rate h.hp) hA).le e.pos.2.2.2.1)

/-- Pay the square of the last-claim bound from its reservation. -/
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

end

/-! Dinur/paper/costdirect.tex eq:payboth and costreuse.tex sec:reuse.
Use the reserved failure price and the feedback estimate on the same
measured ledger. The line and pilot proportions are fixed exactly. -/
namespace Reserve.Valid

variable {r : Reserve} {t : Tariff} {q η R E : ℝ} (h : r.Valid t q η) (e : Ledger)

include h

/-- Pay for the transcript using the last claim and the prefix comparisons. -/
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

/-- Include the full cross comparison in the reserved success cost. -/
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

/-- Charge the mixed failure and transcript success together to the measured allowance. -/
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

end MIPStar.GapFormal.ScalePrice

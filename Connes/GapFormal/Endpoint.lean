import Connes.GapFormal.AllocWeights

/-! Dinur/paper/costmoving.tex, eq:mixroot. Separate the two contributions
to each endpoint before adding the cross comparison. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Allocation
open Moving Real
set_option maxHeartbeats 1200000

/-- Squared inputs at one of the two endpoint types. P uses the common price for the failure term
and the raised price in the transcript term (eq:mixroot). -/
structure Inputs where
  P : ℝ
  raised : ℝ
  J : ℝ
  I : ℝ
  A : ℝ
  C : ℝ
  line : ℝ
  batch : ℝ
  full : ℝ
  p : 0 ≤ P
  r : 0 ≤ raised
  j : 0 ≤ J
  i : 0 ≤ I
  a : 0 ≤ A
  c : 0 ≤ C
  hl : 0 ≤ line
  hb : 0 ≤ batch
  hf : 0 ≤ full

namespace Inputs
variable (e : Inputs) (w : Weights) (z : Bool)

/-- Combine the three measured prices at a chosen P loss (eq:mixroot). -/
def mix (p : ℝ) := w.wp*p+w.wj*e.J+w.wi*e.I
/-- Initial measured cost at the common P loss (eq:mixroot). -/
def base := e.mix w e.P
/-- Measured cost using the raised P loss (eq:mixroot). -/
def high := e.mix w e.raised
/-- Joint motion price of the line and batch contributions (eq:mixroot). -/
def change := w.M*(w.u*e.line+(1-w.u)*e.batch)
/-- Root bound for failure combining measured and displacement costs (eq:mixroot). -/
def failure := √(e.base w)+√(e.change w)

/-- Measured terms in the last-claim estimate (eq:mixroot). -/
def lastMeasured := linePrice*√e.raised + feedback*√(e.high w) + √e.A
/-- Movement terms in the last-claim estimate (eq:mixroot). -/
def lastChange := lineChange*√e.line + feedback*√(e.change w)
/-- Combined last-claim discrepancy bound (eq:mixroot). -/
def last := e.lastMeasured w + e.lastChange w
/-- Cost of the nineteen measured prefix steps (eq:mixroot). -/
def prefixMeasured := 19*w.layout.bc*e.C
/-- Full-prompt change used in prefix consistency (eq:mixroot). -/
def prefixChange := fullChange*√e.full
/-- Consistency bound combining measured and motion errors (eq:mixroot). -/
def consistency := √(e.prefixMeasured w) + e.prefixChange
/-- Convert the last and prefix discrepancies into the initial transcript bound (eq:mixroot). -/
def initial := factor*√((e.last w)^2+(e.consistency w)^2)

/-- The transcript portion of the measured budget at this endpoint (eq:mixroot). -/
def transcript := w.remaining z*e.raised + w.share z*e.high w + w.aa z*e.A + w.ac z*e.C

/-- The transcript portion of the variation budget, including the full return (eq:mixroot). -/
def movement := w.rest*e.line+w.extra*e.change w+w.fullShare*e.full

/-- The measured sum, split at the price paid for the decoder failure (eq:mixroot). -/
def measured := w.wp*e.P+(w.ap z-w.wp)*e.raised + w.aj z*e.J + w.ai z*e.I +
  w.aa z*e.A + w.ac z*e.C

/-- Total independent variation allowance for one endpoint (eq:mixroot). -/
def variation := w.vl*e.line+w.vb*e.batch+w.vf*e.full

/-- The measured mixture is nonnegative for a nonnegative P loss (eq:mixroot). -/
lemma mix_nn {p : ℝ} (hp : 0 ≤ p) : 0 ≤ e.mix w p := by
  have := e.j
  have := e.i
  unfold mix Weights.wi Weights.wp Weights.wj
  positivity

variable {w} (h : w.Checked)
include h

/-- The joint motion price is nonnegative (eq:mixroot). -/
lemma change_nn : 0 ≤ e.change w :=
  mul_nonneg h.m.le (add_nonneg (mul_nonneg h.uBounds.1 e.hl)
    (mul_nonneg (sub_nonneg.mpr h.uBounds.2) e.hb))

/-- The allocation for measured transcript error is nonnegative (eq:mixroot). -/
lemma transcript_nn : 0 ≤ e.transcript w z := by
  have t := h.both z
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg t.y.le e.r)
    (mul_nonneg t.o.le (e.mix_nn w e.r))) (mul_nonneg t.a.le e.a)) (mul_nonneg t.c.le e.c)

/-- The allocation for motion of the transcript is nonnegative (eq:mixroot). -/
lemma movement_nn : 0 ≤ e.movement w := by
  exact add_nonneg (add_nonneg (mul_nonneg h.restPos.le e.hl)
    (mul_nonneg h.extraPos.le (e.change_nn h)))
    (mul_nonneg (div_nonneg (sq_nonneg _) h.splitPos.le) e.hf)

/-- The measured allowance covers both the base and transcript terms (eq:mixroot). -/
lemma measured_le : e.base w + e.transcript w z ≤ e.measured w z := by
  have a := mul_le_mul_of_nonneg_right (h.both z).j e.j
  have b := mul_le_mul_of_nonneg_right (h.both z).i e.i
  unfold base transcript measured high mix Weights.remaining
  linarith only [a,b]

/-- The variation allowance covers the change, movement and share of the cross test (eq:mixroot). -/
lemma variation_le : e.change w + e.movement w + e.full/(2*w.crossShare) ≤
    e.variation w := by
  have a := mul_le_mul_of_nonneg_right h.vBatch e.hb
  have b := mul_le_mul_of_nonneg_right h.vFull e.hf
  rw [add_mul,div_mul_eq_mul_div,one_mul] at b
  unfold movement change variation Weights.rest
  linarith only [a,b]

/-- Split failure into its measured and motion contributions (eq:mixroot). -/
lemma failure_split : Split (e.failure w) (e.base w) (e.change w) :=
  Split.roots (e.mix_nn w e.p) (e.change_nn h)

#print axioms measured_le
#print axioms variation_le
end Inputs
end MIPStar.GapFormal.Signal.Allocation

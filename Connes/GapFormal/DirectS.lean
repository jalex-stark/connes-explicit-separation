import Connes.GapFormal.ThreeEvents
import Connes.GapFormal.TwoBudgets

/-! Dinur/paper/costdirect.tex eq:directS, eq:Efull and eq:payboth.
All budgets are expressed after division by the trial price y. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Signal.Allocation Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1200000

namespace W

/-- Scale Price coefficient for the two-line test (eq:directS). -/
def P₀ : ℝ := 1136831981/99907813
/-- Scale Price coefficient for the line and batch test (eq:directS). -/
def B₀ : ℝ := 13056889/1637833
/-- Squared P price across both orientations (eq:directS). -/
def wp := 2*P₀^2
/-- Squared J price across both orientations (eq:directS). -/
def wj := 2*B₀^2
/-- Weight of the pilot induced by the P and J prices (eq:directS). -/
def wi := B₀^4/(2*P₀^2)
/-- Combined weight of the two tests and the pilot (eq:directS). -/
def totalMix := wp+wj+wi
/-- Independent non-full mass assigned to one orientation (eq:directS). -/
def mixedShare := (1-ν .full)/2
/-- Coefficient for the common event estimate (eq:directS). -/
def γ : ℝ := 5111769/5242880
/-- Upper bound for the accumulated root error in the transcript (eq:directS). -/
def feedback : ℝ := 310049/5000000

/-- The three positive mixed weights factor as the probabilities of two independent style choices
(eq:directS). -/
theorem mixWeights : 0 < wp ∧ 0 < wj ∧ 0 < wi ∧ 0 < u ∧ u < 1 ∧
    wp = u^2*totalMix ∧ wj = 2*u*(1-u)*totalMix ∧ wi = (1-u)^2*totalMix := by
  norm_num [wp,wj,wi,P₀,B₀,totalMix,u]

/-- Normalize both mixed orientations and verify the accumulated feedback allowance (eq:directS). -/
theorem shares : 2*mixedShare+ν .full = 1 ∧ 0 < γ ∧ 0 ≤ feedback ∧
    18*(56/262144) ≤ feedback^2 := by
  norm_num [mixedShare,γ,feedback,ν,F,ind,both]
end W

/-- Squared costs k times loss plus D on active roles, just D on the pilot (eq:directS). -/
structure Ledger where
  P : ℝ
  J : ℝ
  I : ℝ
  A : ℝ
  C : ℝ
  B : ℝ
  pos : 0 ≤ P ∧ 0 ≤ J ∧ 0 ≤ I ∧ 0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ B

/-- Endpoint coefficients remaining after the two local optimizations (eq:directS). -/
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

/-- Part of the measured cost carried by the mixed and pilot tests (eq:directS). -/
def rest := W.wj*e.J + W.wi*e.I
/-- Measured price of the whole line and batch mixture (eq:directS). -/
def mixed := W.wp*e.P + e.rest
/-- Three root contributions to the last-claim discrepancy (eq:directS). -/
def last (t : Tariff) := √(t.dp*e.P)+√(t.dj*e.rest)+t.ar*√e.A

/-- Measured part of eq:directS, with the pilot preserved under inspection. -/
def measured (q : ℝ) :=
  q*(W.P*e.P + W.J*e.J + W.A*e.A + W.C*e.C + W.B*e.B)+W.I*e.I

/-- The mixed and pilot contribution is nonnegative (eq:directS). -/
lemma rest_nn : 0 ≤ e.rest :=
  add_nonneg (mul_nonneg W.mixWeights.2.1.le e.pos.2.1)
    (mul_nonneg W.mixWeights.2.2.1.le e.pos.2.2.1)

/-- The measured mixture cost is nonnegative (eq:directS). -/
lemma mixed_nn : 0 ≤ e.mixed :=
  add_nonneg (mul_nonneg W.mixWeights.1.le e.pos.1) e.rest_nn

/-- E is the correction root and R the combined transcript radius (eq:directS). -/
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

#print axioms W.mixWeights
#print axioms W.shares
#print axioms Ledger.mixed_nn
end MIPStar.GapFormal.ScalePrice

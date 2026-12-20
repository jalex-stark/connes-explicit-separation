import Connes.GapFormal.InspectionFees

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
The two-branch maximum Q is certified by one Young parameter. This
also handles a zero measured cost. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1400000

variable {a h t v k r L D : ℝ}

/-- A supporting line after taking a squared Euclidean norm (sec:direct). -/
def Tune (a h t v k r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ x : ℝ, 0 < x ∧ x < 1 ∧
    a^2/(1-x)*h ≤ r^2*k ∧ a^2/(1-x)*t+v^2/x ≤ r^2

/-- Use one Young parameter to pay the two-root expression from a single budget (sec:direct). -/
theorem Tune.bound (g : Tune a h t v k r) (hl : 0 ≤ L) (hd : 0 ≤ D)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hk : 0 ≤ k) :
    a*√(h*L+t*D)+v*√D ≤ r*√(k*L+D) := by
  obtain ⟨hr,x,hx,hx',hb,hc⟩ := g
  have hs := sub_pos.mpr hx'
  have he : 0 ≤ h*L+t*D := by positivity
  have e := Signal.Allocation.scaled_add hs.le hx.le (show 0 ≤ a^2/(1-x)*(h*L+t*D) by positivity)
    (show 0 ≤ v^2/x*D by positivity)
    (x:=a*√(h*L+t*D)) (y:=v*√D)
    (by rw [mul_pow,sq_sqrt he,← mul_assoc,mul_div_cancel₀ _ hs.ne'])
    (by rw [mul_pow,sq_sqrt hd,← mul_assoc,mul_div_cancel₀ _ hx.ne'])
  rw [sub_add_cancel,one_mul] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [e,mul_le_mul_of_nonneg_right hb hl,mul_le_mul_of_nonneg_right hc hd]

namespace W

/-- Line error coefficient including the degree fraction and line correlation (sec:direct). -/
def lineCut := (1+√(14/262144))/√2 + √(s₀/(1-s₀))
/-- Line multiplier after absorbing the cutoff error (sec:direct). -/
def lineScale := 1+√2*lineCut/(1-cutoff)
/-- Motion coefficient for the line center (sec:direct). -/
def lineDrift := (1/2+1/√2)*√((628/1000)/(1-s₀))
/-- Displacement coefficient for the mixed center (sec:direct). -/
def centerDrift (t : Tariff) := √((628/1000)*(1+t.c)/((1-s₁)*u*totalMix))
/-- Residual feedback cost after absorbing the mixed-center shift (sec:direct). -/
def extra (t : Tariff) := cutoff*(1+centerDrift t)/(1-cutoff)

/-- The absorption cutoff lies strictly between zero and one (sec:direct). -/
lemma cutoff_range : 0 < cutoff ∧ cutoff < 1 := by norm_num [cutoff]

/-- The residual feedback cost is nonnegative (sec:direct). -/
theorem extra_nn (f : Tariff) : 0 ≤ extra f := by
  have h₁ := cutoff_range.1
  have := sub_pos.mpr cutoff_range.2
  unfold extra centerDrift
  positivity

end W

/-- Rational certificates for the last-claim and prefix prices (sec:direct). -/
structure Tuning {t : Tariff} (f : Fees t) where
  H : ℝ
  G : ℝ
  A : ℝ
  p : ℝ
  scale : W.lineScale ≤ H
  drift : W.lineDrift ≤ G
  add : √(628/1000/2) ≤ A
  pure : Tune H (1+1/(f.tp-1)) f.TP G t.k p
  last : Tune 1 (f.g*f.TA) (max (628/1000) (f.TA/2)) A t.k t.ar
  left : (p+W.extra t*√(t.T*W.wp))^2 ≤ t.dp
  right : (W.extra t)^2*t.T ≤ t.dj
  prefixPrice :
    18*(√f.TK+W.prefixFee*√f.TK+√(1256/1000*W.rootError))^2 ≤ t.TC

#print axioms Tune.bound
#print axioms W.extra_nn
end MIPStar.GapFormal.ScalePrice

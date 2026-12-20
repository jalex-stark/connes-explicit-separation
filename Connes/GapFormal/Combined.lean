import Connes.GapFormal.EndpointBound

/-! Dinur/paper/costtranscript.tex eq:ends to costprices.tex eq:singleweighted.
Two endpoint contributions and the cross test use one common vector. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Allocation
open Moving Real
set_option maxHeartbeats 1400000

/-- The record detection lower bound is positive (eq:ends). -/
lemma detect_pos : 0 < detect := by norm_num [detect]

/-- Combine the three square-root terms by Cauchy's inequality (eq:ends). -/
private lemma sum3 {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c ≤ detect) :
    √(a*x)+√(b*y)+√(c*z) ≤ √(x+y+z)*√detect := by
  have h₁ := scaled_add ha hb hx hy (sq_sqrt (mul_nonneg ha hx)).le
    (sq_sqrt (mul_nonneg hb hy)).le
  have h₂ := scaled_add (add_nonneg ha hb) hc (add_nonneg hx hy) hz h₁
    (sq_sqrt (mul_nonneg hc hz)).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt detect_pos.le,mul_comm _ detect]
  exact h₂.trans (mul_le_mul_of_nonneg_right h (by positivity))

variable (e f : Inputs) (B : ℝ) {w : Weights}

/-- Cross error including the mean full-prompt displacement (eq:ends). -/
def cross := √B + √((e.full+f.full)/2)

/-- Combined transcript bound from both initial claims and the cross comparison (eq:ends). -/
def transcript (w : Weights) := e.initial w + f.initial w + cross e f B

/-- Total of both squared failure bounds and the detection-adjusted transcript term (eq:ends). -/
def coverage (w : Weights) :=
  e.failure w ^ 2 + f.failure w ^ 2 + (transcript e f B w)^2/detect

/-- Split the normalized transcript bound across the two budgets (eq:ends). -/
theorem transcript_split (h : w.Checked) (hb : 0 ≤ B) :
    Split (transcript e f B w/√detect)
      (e.transcript w false+f.transcript w true+w.ab*B)
      (e.movement w+f.movement w+(e.full+f.full)/(2*w.crossShare)) := by
  have h₁ := e.initial_split false h
  have h₂ := f.initial_split true h
  have hc := div_nonneg (add_nonneg e.hf f.hf) (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := Split.roots hb hc
  have h₄ := e.transcript_nn false h
  have h₅ := f.transcript_nn true h
  have h₆ := e.movement_nn h
  have h₇ := f.movement_nn h
  have h₈ := mul_nonneg h.cr.le hb
  have h₉ := div_nonneg (add_nonneg e.hf f.hf) (mul_pos (by norm_num : (0:ℝ) < 2) h.crossPos).le
  refine ⟨div_nonneg (add_nonneg (add_nonneg h₁.pos h₂.pos) h₃.pos) (sqrt_nonneg _),
    add_nonneg (add_nonneg h₄ h₅) h₈,add_nonneg (add_nonneg h₆ h₇) h₉,?_⟩
  have m := sum3 h₄ h₅ h₈ (h.both false).h.le (h.both true).h.le
    (div_nonneg zero_le_one h.cr.le) h.inv
  have v := sum3 h₆ h₇ h₉ h.splitPos.le h.splitPos.le h.crossPos.le
    (by unfold Weights.crossShare; linarith)
  rw [← mul_assoc (1/w.ab),div_mul_cancel₀ _ h.cr.ne',one_mul] at m
  have k : w.crossShare*((e.full+f.full)/(2*w.crossShare)) = (e.full+f.full)/2 := by
    have := h.crossPos
    field_simp
  rw [k] at v
  rw [div_le_iff₀ (sqrt_pos.mpr detect_pos),add_mul]
  unfold transcript cross
  linarith only [m,v,h₁.le,h₂.le]

/-- The split permits different weights at the two endpoints (eq:ends). -/
theorem combine {D F G : ℝ} (h : w.Checked) (hb : 0 ≤ B)
    (he : G ≤ coverage e f B w)
    (hd : e.measured w false + f.measured w true + w.ab*B ≤ D)
    (hf : e.variation w + f.variation w ≤ F) : √G ≤ √D + √F := by
  have hi := ((e.failure_split h).norm (f.failure_split h)).norm (transcript_split e f B h hb)
  have hi' := hi.increase (u := D) (v := F)
    (by linarith only [e.measured_le false h,f.measured_le true h,hd])
    (by rw [add_div]; linarith only [e.variation_le h,f.variation_le h,hf])
  have hl := hi'.le
  rw [sq_sqrt (by positivity),div_pow,sq_sqrt detect_pos.le] at hl
  exact (sqrt_le_sqrt he).trans hl

#print axioms transcript_split
#print axioms combine
end MIPStar.GapFormal.Signal.Allocation

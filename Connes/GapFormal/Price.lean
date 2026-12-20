import Connes.GapFormal.ClosedScore

/-! Dinur/paper/schedules.tex. Compare the square roots with exact rational
upper witnesses. The subsequent numerical checks have no real square roots. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgePath BridgeJoin Real
set_option maxHeartbeats 1200000

/-- An upper witness for all eight square roots (sec:schedules). -/
structure Caps (a : Rates) (t r b l tb tl rb rl : ℝ) : Prop where
  ht : √a.t ≤ t
  hr : √a.r ≤ r
  hb : √a.b ≤ b
  hl : √a.l ≤ l
  htb : √a.tb ≤ tb
  htl : √a.tl ≤ tl
  hrb : √a.rb ≤ rb
  hrl : √a.rl ≤ rl

/-- A rational upper bound for the chord price (sec:schedules). -/
def rationalChord (t r b l tb tl rb rl : ℝ) :=
  2 * ((0.816496581 + 0.707106782) * (t + b + tb + (t + l + tl))
    + (r + 0.816496581 * (2*(b+rb)+(l+rl))))

variable {a : Rates} {t r b l tb tl rb rl β v y z : ℝ}

/-- Bound the chord by the rational witnesses for its eight coefficients (sec:schedules). -/
lemma Caps.chord (h : Caps a t r b l tb tl rb rl) :
    a.chord ≤ rationalChord t r b l tb tl rb rl := by
  have s : √(2/3:ℝ) ≤ 0.816496581 := by rw [Real.sqrt_le_iff]; norm_num
  have q : 1 / √(2:ℝ) ≤ 0.707106782 := by
    rw [one_div, ← Real.sqrt_inv, Real.sqrt_le_iff]; norm_num
  unfold Rates.chord chordPrice rationalChord Rates.ordinary Rates.corner
    Rates.mid Rates.special cost
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  gcongr

/-- Certify a closed-stage price from the chord and mask bounds (sec:schedules). -/
theorem Caps.closed (h : Caps a t r b l tb tl rb rl) (hy : √((1-β)⁻¹) ≤ y)
    (hz : (1+4*(1.414213563:ℝ))*(t+b+tb) + rationalChord t r b l tb tl rb rl * y ≤ z) :
    a.closedPrice β ≤ z := by
  have s : √(2:ℝ) ≤ 1.414213563 := by rw [Real.sqrt_le_iff]; norm_num
  have ho : a.ordinary ≤ t+b+tb := add_le_add (add_le_add h.ht h.hb) h.htb
  have hm := add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 4))
  have hh := mul_le_mul hm ho (by unfold Rates.ordinary cost; positivity) (by norm_num)
  unfold Rates.closedPrice
  rw [div_eq_mul_inv,← Real.sqrt_inv]
  exact (add_le_add hh (mul_le_mul h.chord hy (Real.sqrt_nonneg _)
    (a.chord_nn.trans h.chord))).trans hz

/-- Certify the last price with the remaining finite value allowance (sec:schedules). -/
theorem Caps.terminal (h : Caps a t r b l tb tl rb rl)
    (hy : √((1-v)/(2*(1-β))) ≤ y)
    (hz : t+b + rationalChord t r b l tb tl rb rl * y ≤ z) :
    a.endPrice β v ≤ z :=
  (add_le_add (add_le_add h.ht h.hb) (mul_le_mul h.chord hy (Real.sqrt_nonneg _)
    (a.chord_nn.trans h.chord))).trans hz

/-- Use any certified upper price for a nonnegative closed-game coefficient (sec:schedules). -/
theorem closed_cap (c : Rates) (hv : v < 1) (hp : c.closedPrice β ≤ y)
    (hz : y^2 ≤ z*(1-v+y^2)) (hu : z ≤ 1) :
    (c.closedPrice β)^2 / (1-v+(c.closedPrice β)^2) ≤ z := by
  have h₀ : 0 ≤ c.closedPrice β := by
    have := c.chord_nn
    unfold Rates.closedPrice Rates.ordinary cost
    positivity
  have he := pow_le_pow_left₀ h₀ hp 2
  have ht := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg (sub_pos.mpr hv) (sq_nonneg _))).mpr
  linarith only [ht,hz]

#print axioms Caps.chord
#print axioms Caps.closed
#print axioms Caps.terminal
#print axioms closed_cap
end MIPStar.GapFormal.Affine

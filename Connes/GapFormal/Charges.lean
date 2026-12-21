import Connes.GapFormal.Segment

/-! Dinur/paper/schedules.tex. Compare the square roots with exact rational
upper witnesses. The subsequent numerical checks have no real square roots (sec:schedules). -/
noncomputable section
namespace MIPStar.GapFormal.Affine

section
open MIPStar.Connes.Dinur BridgePath BridgeJoin Real
set_option maxHeartbeats 1200000

/-- An upper witness for all eight square roots. -/
structure Caps (a : Rates) (t r b l tb tl rb rl : ℝ) : Prop where
  ht : √a.t ≤ t
  hr : √a.r ≤ r
  hb : √a.b ≤ b
  hl : √a.l ≤ l
  htb : √a.tb ≤ tb
  htl : √a.tl ≤ tl
  hrb : √a.rb ≤ rb
  hrl : √a.rl ≤ rl

/-- A rational upper bound for the chord price. -/
def rationalChord (t r b l tb tl rb rl : ℝ) :=
  2 * ((0.816496581 + 0.707106782) * (t + b + tb + (t + l + tl))
    + (r + 0.816496581 * (2*(b+rb)+(l+rl))))

variable {a : Rates} {t r b l tb tl rb rl β v y z : ℝ}

/-- Bound the chord by the rational witnesses for its eight coefficients. -/
lemma Caps.chord (h : Caps a t r b l tb tl rb rl) :
    a.chord ≤ rationalChord t r b l tb tl rb rl := by
  have s : √(2/3:ℝ) ≤ 0.816496581 := by rw [Real.sqrt_le_iff]; norm_num
  have q : 1 / √(2:ℝ) ≤ 0.707106782 := by
    rw [one_div, ← Real.sqrt_inv, Real.sqrt_le_iff]; norm_num
  unfold Rates.chord chordPrice rationalChord Rates.ordinary Rates.corner
    Rates.mid Rates.special cost
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  gcongr

/-- Certify a closed-stage price from the chord and mask bounds. -/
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

/-- Certify the last price with the remaining finite value allowance. -/
theorem Caps.terminal (h : Caps a t r b l tb tl rb rl)
    (hy : √((1-v)/(2*(1-β))) ≤ y)
    (hz : t+b + rationalChord t r b l tb tl rb rl * y ≤ z) :
    a.endPrice β v ≤ z :=
  (add_le_add (add_le_add h.ht h.hb) (mul_le_mul h.chord hy (Real.sqrt_nonneg _)
    (a.chord_nn.trans h.chord))).trans hz

/-- Use any certified upper price for a nonnegative closed-game coefficient. -/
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

end

/-! Dinur/paper/schedules.tex, direct binary row. Each root is rounded
up at scale 10^12 and verified by an exact comparison of squares.
No numerical oracle is imported (sec:schedules). -/
section
open MIPStar.Connes.Dinur BridgePath
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Eight squared charges for the first closed trial. -/
lemma caps66 : Caps (Rates.bits 66 66 34 33 14 2 5 2)
    (84957342/10^12) (1953065395/10^12) (18688124/10^12) (18688124/10^12)
    (42478753/10^12) (42478753/10^12) (976534560/10^12) (976534560/10^12) := by
  constructor <;> rw [Real.sqrt_le_iff] <;>
    norm_num [Rates.bits, Rates.ratio, Rates.survival, max_def]

/-- Eight squared charges for the second closed trial. -/
lemma caps59 : Caps (Rates.bits 59 59 30 29 10 2 3 2)
    (114186322/10^12) (1380393419/10^12) (52857996/10^12) (52857996/10^12)
    (80742000/10^12) (80742000/10^12) (976086479/10^12) (976086479/10^12) := by
  constructor <;> rw [Real.sqrt_le_iff] <;>
    norm_num [Rates.bits, Rates.ratio, Rates.survival, max_def]

/-- Eight squared charges for the terminal trial. -/
lemma caps31 : Caps (Rates.bits 31 31 16 14 9 2 3 1)
    (14616072193/10^12) (124879775554/10^12) (4784177905/10^12) (2762146401/10^12)
    (13638979050/10^12) (10416703885/10^12) (89000357005/10^12) (89000357005/10^12) := by
  constructor <;> rw [Real.sqrt_le_iff] <;>
    norm_num [Rates.bits, Rates.ratio, Rates.survival, max_def]

/-- First closed row. The stronger Ticket input can be used directly. -/
theorem cap66 :
    let z := (Rates.bits 66 66 34 33 14 2 5 2).closedPrice (bias 3000 600)
    z^2 / (1-4342/1000000+z^2) ≤ 0.000392 := by
  apply closed_cap (y:=0.019703) _ (by norm_num) _ (by norm_num) (by norm_num)
  apply caps66.closed (y:=1936491673104/10^12)
  · rw [Real.sqrt_le_iff]; norm_num [bias, max_def]
  · norm_num [rationalChord]

/-- Second closed row. -/
theorem cap59 :
    let z := (Rates.bits 59 59 30 29 10 2 3 2).closedPrice (bias 160 40)
    z^2 / (1-0.000392+z^2) ≤ 0.000317 := by
  apply closed_cap (y:=0.017778) _ (by norm_num) _ (by norm_num) (by norm_num)
  apply caps59.closed (y:=1732050807569/10^12)
  · rw [Real.sqrt_le_iff]; norm_num [bias, max_def]
  · norm_num [rationalChord]

/-- Terminal coefficient at exactly the previous stage's output bound. -/
theorem cap31 :
    (Rates.bits 31 31 16 14 9 2 3 1).endPrice (bias 96 32) 0.000317 ≤ 0.964607 := by
  apply caps31.terminal (y:=1060492043818/10^12)
  · rw [Real.sqrt_le_iff]; norm_num [bias, max_def]
  · norm_num [rationalChord]

end

end MIPStar.GapFormal.Affine

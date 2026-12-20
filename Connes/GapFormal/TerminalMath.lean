import Connes.GapFormal.ClosedScore

/-! Dinur/paper/segment.tex, eq:terminal-power. Scalar rescaling for
the mean of the four data cells and the two uniform squared chords. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open Real
set_option maxHeartbeats 800000

/-- If each tested old win can move by at most b in norm, so can the root mean square. This form
only needs one cell below the average (eq:terminal-power). -/
lemma four_average {s p a b x y z t : ℝ} (hp : 0 ≤ p)
    (h₁ : s ≤ √(p*x) + b) (h₂ : s ≤ √(p*y) + b)
    (h₃ : s ≤ √(p*z) + b) (h₄ : s ≤ √(p*t) + b)
    (h : √((x+y+(z+t))/4) ≤ a) : s ≤ √p * a + b := by
  have he {u} (hu : u ≤ (x+y+(z+t))/4) : √(p*u) + b ≤ √p * a + b := by
    rw [Real.sqrt_mul hp]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hu).trans h) (Real.sqrt_nonneg p)) b
  by_contra! hn
  have ha : (x+y+(z+t))/4 < x := lt_of_not_ge fun h' => hn.not_ge (h₁.trans (he h'))
  have hb : (x+y+(z+t))/4 < y := lt_of_not_ge fun h' => hn.not_ge (h₂.trans (he h'))
  have hc : (x+y+(z+t))/4 < z := lt_of_not_ge fun h' => hn.not_ge (h₃.trans (he h'))
  have hd : (x+y+(z+t))/4 < t := lt_of_not_ge fun h' => hn.not_ge (h₄.trans (he h'))
  linarith only [ha,hb,hc,hd]

/-- Absorb the normalization of both squared path bounds into the final price
(eq:terminal-power). -/
theorem terminal_price (c : Rates) {p v β s a b : ℝ} (hp : 0 < p)
    (hv : v < 1) (hb : β < 1)
    (ha : a ≤ c.chord ^ 2 * ((1-p)/(p*(1-β))))
    (hd : b ≤ c.chord ^ 2 * ((1-p)/(p*(1-β))))
    (h : s ≤ √p * (√v + √(1-v)*√((a+b)/4)) + c.step * √(1-p)) :
    s ≤ √p*√v + c.endPrice β v * √(1-p) := by
  have hv' := sub_pos.mpr hv
  have hb' := sub_pos.mpr hb
  have hw : (a+b)/4 ≤ c.chord^2 * ((1-p)/(2*p*(1-β))) := by
    have h₂ := add_le_add ha hd
    rw [show c.chord^2 * ((1-p)/(2*p*(1-β))) =
      (c.chord^2 * ((1-p)/(p*(1-β))) + c.chord^2 * ((1-p)/(p*(1-β)))) / 4 by field_simp; ring]
    exact div_le_div_of_nonneg_right h₂ (by norm_num)
  have he : √p * (√(1-v)*√((a+b)/4)) ≤
      c.chord * √((1-v)/(2*(1-β))) * √(1-p) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul hv'.le, ← Real.sqrt_mul hp.le,
      ← Real.sqrt_sq c.chord_nn, ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by positivity))]
    congr 1
    rw [Real.sq_sqrt (sq_nonneg _)]
    field_simp
  unfold Rates.endPrice
  linarith only [he,h]

#print axioms four_average
#print axioms terminal_price
end MIPStar.GapFormal.Affine

import Connes.GapFormal.SupportTune

/-! Dinur/paper/costdirect.tex, line and center constants.
Use rational upward bounds after cancelling the two factors of √2. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1400000

namespace W

/-- Rational upper bound for the square root of two (sec:direct). -/
lemma rootTwo : √2 ≤ 14142135623731/10000000000000 := by
  apply sqrt_le_iff.mpr; norm_num

/-- Certified upper bound for the line scale after absorption (sec:direct). -/
theorem scale_bound : lineScale ≤ 4037622483197/2000000000000 := by
  have h : √(14/262144) ≤ 18269811459/2500000000000 := by apply sqrt_le_iff.mpr; norm_num
  have e : √(s₀/(1-s₀)) ≤ 40266009019/5000000000000 := by
    apply sqrt_le_iff.mpr; norm_num [s₀]
  unfold lineScale lineCut
  rw [mul_add,mul_div_cancel₀ _ (by positivity : √2 ≠ 0)]
  have ht := mul_le_mul rootTwo e (sqrt_nonneg _) (by norm_num)
  rw [← le_sub_iff_add_le',div_le_iff₀ (sub_pos.mpr cutoff_range.2)]
  unfold cutoff
  linarith only [h,ht]

/-- Certified upper bound for line drift (sec:direct). -/
theorem drift_bound : lineDrift ≤ 9566203030143/10000000000000 := by
  have h : 1/√2 = √2/2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num),← sq,sq_sqrt (by norm_num)]
    ring
  have e : √((628/1000)/(1-s₀)) ≤ 7924902070999/10000000000000 := by
    apply sqrt_le_iff.mpr; norm_num [s₀]
  unfold lineDrift
  rw [h]
  exact (mul_le_mul (add_le_add_right (div_le_div_of_nonneg_right rootTwo
    (by norm_num : (0:ℝ) ≤ 2)) _) e (sqrt_nonneg _) (by norm_num)).trans (by norm_num)

/-- Upper-bound the residual mixed-center feedback by the supplied scalar (sec:direct). -/
lemma extra_bound {t : Tariff} {v z : ℝ} (h : centerDrift t ≤ v)
    (hz : cutoff*(1+v)/(1-cutoff) ≤ z) : extra t ≤ z :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right h _)
    cutoff_range.1.le) (sub_nonneg.mpr cutoff_range.2.le)).trans hz

/-- Fit the squared line contribution, including feedback, into the P allowance (sec:direct). -/
lemma left_bound {t : Tariff} {p x y : ℝ} (hp : 0 ≤ p) (hx : extra t ≤ x)
    (hy : √(t.T*wp) ≤ y) (he : (p+x*y)^2 ≤ t.dp) :
    (p+extra t*√(t.T*wp))^2 ≤ t.dp :=
  (pow_le_pow_left₀ (add_nonneg hp (mul_nonneg (extra_nn _) (sqrt_nonneg _)))
    (add_le_add_right (mul_le_mul hx hy (sqrt_nonneg _) ((extra_nn t).trans hx)) _) 2).trans he

/-- Fit all eighteen prefix changes into the consistency allowance (sec:direct). -/
lemma prefix_bound {t : Tariff} {f : Fees t} {x y : ℝ}
    (hx : √f.TK ≤ x) (hy : √(1256/1000*rootError) ≤ y)
    (h : 18*(x+prefixFee*x+y)^2 ≤ t.TC) :
    18*(√f.TK+prefixFee*√f.TK+√(1256/1000*rootError))^2 ≤ t.TC := by
  have hf : 0 ≤ prefixFee := by norm_num [prefixFee]
  have e := add_le_add (add_le_add hx (mul_le_mul_of_nonneg_left hx hf)) hy
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2)
    (by norm_num : (0:ℝ) ≤ 18)).trans h

end W
#print axioms W.scale_bound
#print axioms W.drift_bound
#print axioms W.prefix_bound
end MIPStar.GapFormal.ScalePrice

module

public import Connes.RootSOS.HeatSpec
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
/-! FINITE2 §2, iteration. A direct square-root estimate avoids both case
thresholds and the factor 1/λ of summing a geometric series of norm bounds. -/

namespace MIPStar.Connes.RootSOS

/-- If the step d drops b by at least d² and b is bounded by 512(d²+ε),
the root energy pays for all but √ε of the step. -/
theorem heat_scalar {b b' d ε : ℝ} (hb' : 0 ≤ b') (hd : 0 ≤ d)
    (he : 0 ≤ ε) (drop : b' ≤ b - d^2) (gap : b/512 ≤ d^2 + ε) :
    d ≤ 46 * (Real.sqrt b - Real.sqrt b') + Real.sqrt ε := by
  have hbb : b' ≤ b := drop.trans (sub_le_self _ (sq_nonneg d))
  have hb := hb'.trans hbb
  have s := Real.sqrt_le_sqrt hbb
  have he' := Real.sqrt_nonneg ε
  have upper : Real.sqrt b ≤ 23 * (d + Real.sqrt ε) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [gap, sq_nonneg d, he, Real.sq_sqrt he, mul_nonneg hd he']
  have price : d^2 ≤
      46 * (Real.sqrt b - Real.sqrt b') * (d + Real.sqrt ε) := by
    have a := mul_le_mul_of_nonneg_left (add_le_add upper (s.trans upper))
      (sub_nonneg.mpr s)
    nlinarith only [a, drop, Real.sq_sqrt hb, Real.sq_sqrt hb']
  rcases (add_nonneg hd he').eq_or_lt with z | p
  · linarith
  · have h : (d - Real.sqrt ε) * (d + Real.sqrt ε) ≤
        46 * (Real.sqrt b - Real.sqrt b') * (d + Real.sqrt ε) := by
      nlinarith only [price, sq_nonneg (Real.sqrt ε)]
    exact sub_le_iff_le_add.mp (le_of_mul_le_mul_right h p)

#print axioms heat_scalar
end MIPStar.Connes.RootSOS

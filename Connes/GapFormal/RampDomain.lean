import Connes.GapFormal.RetainedGain

/-! Dinur/paper/costscaleprice.tex eq:scalederivative. Use
s=((1-u)/u)^5 with u in [0,1]. At an eigenvalue y^5 the cutoff is
the clipped 74th power of y u/(1-u). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

/-- The saturation point of the cutoff at y^5 (eq:scalederivative). -/
def knot (y : ℝ) := 1/(1+y)
/-- Clipped power of a spectral coordinate after changing the scale variable
(eq:scalederivative). -/
def wave (y u : ℝ) := (y*u/max (1-u) (y*u))^74
/-- Squared scale as a function of the bounded parameter (eq:scalederivative). -/
def radius (u : ℝ) := (1-u)^10/u^10
/-- Volume density in the bounded parameter (eq:scalederivative). -/
def volumeWeight (u : ℝ) := 10*(1-u)^9/u^11
/-- Logarithmic derivative of an unsaturated positive cutoff (eq:scalederivative). -/
def speed (u : ℝ) := 74/(u*(1-u))

/-- The transition point is positive for a nonnegative coordinate (eq:scalederivative). -/
lemma knot_pos (h : 0 ≤ y) : 0 < knot y := by unfold knot; positivity

/-- The transition point lies at most at one (eq:scalederivative). -/
lemma knot_le (h : 0 ≤ y) : knot y ≤ 1 := by
  rw [knot,div_le_iff₀ (by positivity)]
  linarith

/-- A larger coordinate reaches saturation earlier (eq:scalederivative). -/
lemma knot_anti (p : 0 ≤ x) (h : x ≤ y) : knot y ≤ knot x :=
  one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The clipping denominator is positive under the stated conditions (eq:scalederivative). -/
lemma denom (h : 0 < y) (u : ℝ) : 0 < max (1-u) (y*u) := by
  rcases le_or_gt u 0 with l|l
  · exact lt_max_of_lt_left (by linarith)
  exact lt_max_of_lt_right (by positivity)

/-- The clipped power is nonnegative (eq:scalederivative). -/
lemma wave_nn (y u : ℝ) : 0 ≤ wave y u := Even.pow_nonneg (by decide : Even 74) _

/-- The zero coordinate has zero cutoff at all scales (eq:scalederivative). -/
lemma zero_wave (u : ℝ) : wave 0 u = 0 := by simp [wave]
/-- The cutoff vanishes at the initial parameter (eq:scalederivative). -/
lemma wave_zero (y : ℝ) : wave y 0 = 0 := by simp [wave]

/-- Evaluate the cutoff before saturation (eq:scalederivative). -/
lemma unsat (h : 0 ≤ y) (p : u ≤ knot y) :
    wave y u = (y*u/(1-u))^74 := by
  rw [knot,le_div_iff₀ (by positivity)] at p
  rw [wave,max_eq_left (by nlinarith only [p] : y*u ≤ 1-u)]

/-- The cutoff equals one after saturation (eq:scalederivative). -/
lemma sat (h : 0 < y) (p : knot y ≤ u) : wave y u = 1 := by
  have e := denom h u
  rw [knot,div_le_iff₀ (by positivity)] at p
  have g : 1-u ≤ y*u := by nlinarith only [p]
  rw [max_eq_right g] at e
  rw [wave,max_eq_right g,div_self e.ne',one_pow]

/-- The clipped power is at most one (eq:scalederivative). -/
lemma wave_le (h : 0 ≤ y) (p : 0 ≤ u) : wave y u ≤ 1 := by
  rcases h.eq_or_lt with a|a
  · rw [← a,zero_wave]; norm_num
  exact pow_le_one₀ (div_nonneg (by positivity) (denom a u).le)
    ((div_le_one (denom a u)).mpr (le_max_right ..))

/-- The volume density is nonnegative on the integration interval (eq:scalederivative). -/
lemma weight_nn (h : u ∈ Icc (0:ℝ) 1) : 0 ≤ volumeWeight u :=
  div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr h.2) _))
    (pow_nonneg h.1 _)

#print axioms unsat
#print axioms sat
#print axioms wave_le
end MIPStar.GapFormal.ScalePrice.Grove.Ramp

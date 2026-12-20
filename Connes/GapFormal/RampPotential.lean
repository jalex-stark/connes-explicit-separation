import Connes.GapFormal.RampIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Explicit primitive and
its behavior at the possibly singular left endpoint. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000

open Bill intervalIntegral

/-- The integrand of the explicit primitive in eq:scalederivative. -/
def potentialWeight (f : ℝ → ℝ) (x : ℝ) := f x * x^(-1-powerRatio)

/-- The primitive b in eq:scalederivative, evaluated using real powers. -/
def potential (f : ℝ → ℝ) (x : ℝ) :=
  x^powerRatio * ∫ y in (0:ℝ)..x, potentialWeight f y

/-- The derivative specified by the scalar equation of eq:scalederivative.
It has the value zero at the origin for the supported penalties. -/
def potentialSlope (f : ℝ → ℝ) (x : ℝ) := (f x + powerRatio*potential f x)/x

variable {f : ℝ → ℝ} {η x : ℝ}

/-- Near zero the product defining the primitive integrand vanishes.
Truncating the base of the negative power gives continuity in eq:scalederivative. -/
lemma weight_cont (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1) := by
  have a : Continuous (fun x : ℝ => max η x) := by fun_prop
  have b : Continuous (fun x : ℝ => (max η x)^(-1-powerRatio)) :=
    a.rpow_const fun x => Or.inl ((pos.trans_le (le_max_left _ x)).ne')
  refine (c.mul b.continuousOn).congr ?_
  intro u hu
  simp only [Pi.mul_apply]
  by_cases h : η ≤ u
  · simp only [potentialWeight,max_eq_right h]
  · simp only [potentialWeight,zero u ⟨hu.1,(le_of_not_ge h)⟩,zero_mul]

/-- The explicit primitive vanishes on the same initial interval as f in
eq:scalederivative. -/
lemma potential_zero (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (hx : x ∈ Icc (0:ℝ) η) :
    potential f x = 0 := by
  have h : EqOn (potentialWeight f) (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    intro y hy
    rw [potentialWeight,zero y ⟨hy.1,hy.2.trans hx.2⟩,zero_mul]
  simp [potential,integral_congr h]

/-- Both factors of the explicit primitive extend continuously through zero
in eq:scalederivative. -/
lemma potential_cont (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1)) :
    ContinuousOn (potential f) (Icc (0:ℝ) 1) := by
  have c : Continuous (fun x : ℝ => x^powerRatio) :=
    Real.continuous_rpow_const (by norm_num [powerRatio,t])
  apply c.continuousOn.mul
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  refine continuousOn_primitive_interval ?_
  rw [uIcc_of_le zero_le_one]
  exact w.integrableOn_Icc

/-- The slope also extends by zero in eq:scalederivative. -/
lemma slope_cont (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    ContinuousOn (potentialSlope f) (Icc (0:ℝ) 1) := by
  have w := potential_cont (weight_cont c pos zero)
  have d : Continuous (fun x : ℝ => max η x) := by fun_prop
  have e := (c.add ((continuousOn_const (c := powerRatio)).mul w)).div d.continuousOn
    (fun x _ => (pos.trans_le (le_max_left _ x)).ne')
  refine e.congr ?_
  intro u hu
  simp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply]
  by_cases h : η ≤ u
  · simp only [potentialSlope,max_eq_right h]
  · have m : u ∈ Icc (0:ℝ) η := ⟨hu.1,le_of_not_ge h⟩
    simp only [potentialSlope,zero u m,potential_zero zero m,mul_zero,add_zero,zero_div]

#print axioms potential_zero
#print axioms potential_cont
#print axioms slope_cont
end MIPStar.GapFormal.ScalePrice.Grove.Ramp

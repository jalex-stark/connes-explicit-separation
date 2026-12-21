import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational interval changes for the spectral price and the scale primitive. -/
namespace MIPStar.GapFormal

/-- Homogeneous coordinates on a closed interval. Clearing the positive
denominator exposes the Bernstein coefficients without storing a table. -/
lemma intervalCoords {x a b : ℝ} (h : a ≤ x) (k : x ≤ b) (h' : a < b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 < u+v ∧ x = (a*u+b*v)/(u+v) := by
  refine ⟨b-x,x-a,sub_nonneg.mpr k,sub_nonneg.mpr h,?_,?_⟩
  · linarith only [h']
  · rw [eq_div_iff (by linarith only [h'] : b-x+(x-a) ≠ 0)]
    ring

/-- Split once at a rational breakpoint and parameterize either closed interval. -/
lemma splitCoords {x a b c : ℝ} (h : a ≤ x) (k : x ≤ c) (s : a < b ∧ b < c) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 < u+v ∧
      (x = (a*u+b*v)/(u+v) ∨ x = (b*u+c*v)/(u+v)) := by
  rcases le_total x b with l|l
  · obtain ⟨u,v,hu,hv,hs,e⟩ := intervalCoords h l s.1
    exact ⟨u,v,hu,hv,hs,.inl e⟩
  · obtain ⟨u,v,hu,hv,hs,e⟩ := intervalCoords l k s.2
    exact ⟨u,v,hu,hv,hs,.inr e⟩

end MIPStar.GapFormal

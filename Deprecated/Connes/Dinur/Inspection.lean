import Connes.Dinur.Inspection
import Deprecated.Connes.Dinur.Subspace

/-! Declarations formerly in `Connes.Dinur.Inspection` that no main theorem uses. -/

/-! Scalar and finite checks for subspace inspection. The integer
tail recurrence is proved against the sum, then run in the kernel.
The Hilbert and rate implications consume the paper estimates. -/
namespace MIPStar.Connes.Dinur.Inspection
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem binary_lengths :
    let L₁ := 2 * 2^(2*(588+1)*7)
    let L₂ := (4*588+L₁) * 2^(16*(66+1))
    let L₃ := (4*66+L₂) * 2^(12*(59+1))
    let L₄ := (2*59+2*L₃) * 2^(11*(31+1))
    2^10392 < L₄ ∧ L₄ < 2^10393 := by decide +kernel

theorem mixed_lengths :
    let L₁ := 10752*30*2^283
    let L₂ := (4*450000+L₁) * 2^(88+22+48+2)
    let L₃ := (4*88+L₂) * 2^(2*55+10+56+2)
    let L₄ := (2*56+2*L₃) * 2^(11*(31+1))
    2^992 < L₄ ∧ L₄ < 2^993 := by decide +kernel

section
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The middle three steps are taken on y. Moving from x to y and
back is charged just twice, independent of the number of steps. -/
theorem segment (U V : E →ₗᵢ[ℝ] E) (x y : E) (a b : E) :
    ‖U x - V x‖ ≤ 2 * ‖x-y‖ + ‖U y-a‖ + ‖a-b‖ + ‖b-V y‖ := by
  have t := dist_triangle (U x) (U y) (V x)
  have u := dist_triangle (U y) a (V x)
  have v := dist_triangle a b (V x)
  have w := dist_triangle b (V y) (V x)
  rw [U.isometry.dist_eq] at t
  rw [V.isometry.dist_eq, dist_comm y x] at w
  simp only [dist_eq_norm] at t u v w
  linarith only [t,u,v,w]
end

theorem cap {s P C Δ : ℝ} (hs : s ≤ P) (hΔ : 0 < Δ)
    (h : Δ * P ≤ C^2*(1-P)) :
    s ≤ C^2/(Δ+C^2) := by
  apply hs.trans
  apply (le_div_iff₀ (by positivity : 0 < Δ+C^2)).mpr
  linarith only [h]

theorem doubling {s P C Δ : ℝ} (hs : s ≤ P) (hΔ : 0 < Δ)
    (hc : C^2 ≤ 1/4) (h : Δ * P ≤ C^2*(1-P)) :
    min (2*Δ) (1/2) ≤ 1-s := by
  have b := cap hs hΔ h
  by_cases hp : s ≤ 1/2
  · exact (min_le_right _ _).trans (by linarith only [hp])
  have r := (le_div_iff₀ (by positivity : 0 < Δ+C^2)).mp b
  refine (min_le_left _ _).trans ?_
  nlinarith only [r,hp,hΔ,hc,mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ 1-s by nlinarith only [r,hp,hΔ])]

#print axioms binary_lengths
#print axioms mixed_lengths
#print axioms segment
#print axioms cap
#print axioms doubling
end MIPStar.Connes.Dinur.Inspection

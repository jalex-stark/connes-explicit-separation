module

public import Connes.ProbeWindow.Select

@[expose] public section
/-! The signed excess of CommonCut with the joint projection test.
The energy term of the test is divided by 28 on the diluted tuple.
Its coefficient drops to 2²⁶/7 on the original tuple. -/
namespace MIPStar.Connes.ProbeWindow
open CommonCut (Route Schedule First excess excess_apply)
open ThomGame.Analysis Gauge
open FaceTest (integrated)
open Wide (outside outside_proj)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {sch : Schedule γ β ν η ρ}
variable {a : Route sch U n} {c : Channel U β} {p B O z : CMatrix d}

theorem projection (j : Joint a) (b : First a c) (i : Fin n) (hp : IsStarProjection p)
    (hm : (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (b.Q i)).re)
    (hz : IsStarProjection z) :
    excess p a.B (outside (Cover.state 0 a.F i)) z ≤ (2^32/28) * matrixCoordinateEnergy U z := by
  rw [excess_apply]
  have h₁ := normalizedTrace_mul_re_mono hp.nonneg hz.le_one
  rw [mul_one] at h₁
  have h₂ := normalizedTrace_mul_re_mono hz.nonneg hp.le_one
  rw [mul_one,normalizedTrace_mul_comm] at h₂
  have hB := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ a.base hz.nonneg)).1
  have hO := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _
    (outside_proj (Cover.state 0 a.F i)).nonneg hz.nonneg)).1
  have hF := (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ (a.proj i).nonneg)).1
  have hE := matrixCoordinateEnergy_nonneg U z
  by_cases ht : (normalizedTrace z).re ≤ 59/64 * (normalizedTrace (a.F i)).re
  · by_contra! hh
    exact j i z hz (by linarith only [h₂,hB,hO,hE,hh]) ht
      (by linarith only [h₂,hO,hE,hh]) (by linarith only [h₂,hB,hE,hh])
      (by linarith only [h₂,hO,hh])
  linarith only [h₁,hB,hO,hF,hE,not_le.mp ht,hm,b.massQ i]

theorem overlap [NeZero h] {a : Route sch (Layered.dilute U) n}
    {c : Channel (Layered.dilute U) β} (j : Joint a) (b : First a c) (i : Fin n)
    (hp : IsStarProjection p)
    (hm : (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (b.Q i)).re)
    (hz : IsSelfAdjoint z) :
    excess p a.B (outside (Cover.state 0 a.F i)) (z*z) ≤
      (2^26/7) * Real.sqrt (matrixCoordinateEnergy U z * hsNorm z ^ 2) := by
  let K := excess p a.B (outside (Cover.state 0 a.F i))
  have hk : ∀ y, IsStarProjection y → ((7*(1/2:ℝ)^26) • K : CMatrix d →ₗ[ℝ] ℝ) y ≤
      matrixCoordinateEnergy U y := by
    intro y hy
    have ht := projection j b i hp hm hy
    rw [Layered.energy] at ht
    rw [LinearMap.smul_apply,smul_eq_mul]
    unfold K
    linarith only [ht]
  have he := integrated hk hz
  rw [LinearMap.smul_apply,smul_eq_mul] at he
  unfold K at he
  linarith only [he]

end MIPStar.Connes.ProbeWindow

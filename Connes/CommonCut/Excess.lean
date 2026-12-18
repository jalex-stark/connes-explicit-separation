module

public import Connes.FaceTest.Integral
public import Connes.CommonCut.Probe

@[expose] public section
/-!
# The excess of a recovered image on a low-rank subspace

The image of every excluded test has either large energy, large
rank, or substantial leakage. The coefficient 3/5 accounts for
the rank gap between the test and the forbidden projections.
The remaining 2/5 pays for both leakage tests together.
-/
namespace MIPStar.Connes.CommonCut

open ThomGame.Analysis Gauge
open FaceTest (integrated)
open Wide (outside outside_proj)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {sch : Schedule γ β ν η ρ}
variable {a : Route sch U n} {c : Channel U β} {p B O z : CMatrix d}

noncomputable def excess (p B O : CMatrix d) : CMatrix d →ₗ[ℝ] ℝ :=
  (5/2:ℝ) • fee p - (3/2:ℝ) • fee 1 - (2^32:ℝ) • fee B - (16:ℝ) • fee O

theorem excess_apply (p B O z : CMatrix d) :
    excess p B O z = 5/2*(normalizedTrace (p*z)).re - 3/2*(normalizedTrace z).re -
      2^32*(normalizedTrace (B*z)).re - 16*(normalizedTrace (O*z)).re := by
  simp only [excess,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,fee,
    LinearMap.coe_mk,AddHom.coe_mk,one_mul]

theorem projection (b : First a c) (i : Fin n) (hp : IsStarProjection p)
    (hm : (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (b.Q i)).re)
    (hz : IsStarProjection z) :
    excess p a.B (outside (Cover.state 0 a.F i)) z ≤ 2^32 * matrixCoordinateEnergy U z := by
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
    exact a.exclude i z hz (by linarith only [h₂,hB,hO,hE,hh]) ht
      (by linarith only [h₂,hO,hE,hh]) (by linarith only [h₂,hB,hE,hh])
      (by linarith only [h₂,hB,hO,hh])
  linarith only [h₁,hB,hO,hF,hE,not_le.mp ht,hm,b.massQ i]

theorem overlap [NeZero h] {a : Route sch (Layered.dilute U) n}
    {c : Channel (Layered.dilute U) β} (b : First a c) (i : Fin n)
    (hp : IsStarProjection p)
    (hm : (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (b.Q i)).re)
    (hz : IsSelfAdjoint z) :
    excess p a.B (outside (Cover.state 0 a.F i)) (z*z) ≤
      2^28 * Real.sqrt (matrixCoordinateEnergy U z * hsNorm z ^ 2) := by
  let K := excess p a.B (outside (Cover.state 0 a.F i))
  have hk : ∀ y, IsStarProjection y → (((1/2:ℝ)^28) • K : CMatrix d →ₗ[ℝ] ℝ) y ≤
      matrixCoordinateEnergy U y := by
    intro y hy
    have ht := projection b i hp hm hy
    rw [Layered.energy] at ht
    rw [LinearMap.smul_apply,smul_eq_mul]
    unfold K
    linarith only [ht]
  have he := integrated hk hz
  rw [LinearMap.smul_apply,smul_eq_mul] at he
  unfold K at he
  linarith only [he]

end MIPStar.Connes.CommonCut

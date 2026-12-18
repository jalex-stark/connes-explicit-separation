module

public import Connes.BroadClip.Leak
public import Connes.ATCutCredit.One

@[expose] public section
/-!
# Movement by testing the rounded projection against its input

The trace mismatch of Y and its spectral projection W is at most
16/7 times the variance of Y. For Y = F(P), move the pairing from
P to W through the adjoint. Only the distance between P and W
multiplies that adjoint defect.
-/
namespace MIPStar.Connes.ATCutMass

open ThomGame.Analysis Refine
open BroadClip (PairBound)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β s : ℝ}
  {c : Channel U β} {X W P Y : CMatrix d}

theorem scalar (hs : s ∈ Set.Icc (1/2:ℝ) (9/16)) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x + spectralStep s x - 2 * (spectralStep s x * x) ≤ 16/7*(x-x*x) := by
  unfold spectralStep
  by_cases h : s ≤ x
  · rw [ite_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr (hs.1.trans h)) (sub_nonneg.mpr hu),hu]
  rw [ite_eq_right h]
  linarith only [mul_nonneg hx (sub_nonneg.mpr ((not_le.mp h).le.trans hs.2))]

theorem mismatch (hy : 0 ≤ Y) (hu : Y ≤ 1) (hs : s ∈ Set.Icc (1/2:ℝ) (9/16)) :
    Y + matrixSpectralCut Y s - (2:ℝ) • (matrixSpectralCut Y s * Y) ≤ (16/7:ℝ) • (Y-Y*Y) := by
  have h (x : ℝ) (hx : x ∈ spectrum ℝ Y) :
      x + spectralStep s x - 2 * (spectralStep s x * x) ≤ 16/7*(x-x*x) := by
    have he : cfc (fun t : ℝ => t) Y ≤ 1 := (cfc_id' ℝ Y hy.isSelfAdjoint).trans_le hu
    exact scalar hs (spectrum_nonneg_of_nonneg hy hx)
      ((cfc_le_one_iff _ Y (Y.finite_real_spectrum.continuousOn _) hy.isSelfAdjoint).mp he _ hx)
  have hh := cfc_mono (a:=Y) h (Y.finite_real_spectrum.continuousOn _)
    (Y.finite_real_spectrum.continuousOn _)
  rw [cfc_sub _ _ Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_add Y (fun x : ℝ => x) (spectralStep s) (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ Y (Y.finite_real_spectrum.continuousOn _),
    cfc_mul (spectralStep s) (fun x : ℝ => x) Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ Y (Y.finite_real_spectrum.continuousOn _),
    cfc_sub (fun x : ℝ => x) (fun x => x*x) Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_mul (fun x : ℝ => x) (fun x => x) Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ Y hy.isSelfAdjoint] at hh
  exact hh

theorem back (a : PairBound c (2^26)) (hw : 0 ≤ W) :
    hsNorm (W-c.T W)^2 ≤ 2^27*matrixCoordinateEnergy U W := by
  have ht := normalizedTrace_re_mono
    ((Gauge.Preserves.mk c.unital' c.pos' c.trace').kadison hw.isSelfAdjoint)
  rw [c.trace'] at ht
  have hh := a W
  rw [hw.isSelfAdjoint.star_eq,mul_sub,normalizedTrace_sub,Complex.sub_re,c.pairing,
    normalizedTrace_mul_comm (c.T W)] at hh
  rw [hsNorm_sub_sq_selfAdjoint hw.isSelfAdjoint (c.pos' _ hw).isSelfAdjoint]
  linarith only [ht,hh]

theorem compare [NeZero d] (c : Channel U β) (hw : IsStarProjection W) :
    (normalizedTrace (W*c.F P)).re - (normalizedTrace (W*P)).re ≤
      hsNorm (W-c.T W) * hsNorm (W-P) := by
  have h := (le_abs_self _).trans (abs_normalizedTrace_pairing_re_le (W-c.T W) (W-P))
  rw [(hw.isSelfAdjoint.sub (c.pos' _ hw.nonneg).isSelfAdjoint).star_eq,
    sub_mul,mul_sub,mul_sub,normalizedTrace_sub,normalizedTrace_sub,normalizedTrace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re] at h
  have ht := normalizedTrace_mul_re_mono hw.nonneg (Pulse.map_le c hw.le_one)
  rw [mul_one,c.pairing] at ht
  rw [c.pairing]
  linarith only [h,ht,congrArg (fun X => (normalizedTrace X).re) hw.isIdempotentElem.eq]

end
end MIPStar.Connes.ATCutMass

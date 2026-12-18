module

public import Connes.Occupied.Coverage
public import Connes.Survey.Marker

@[expose] public section
/-! A low threshold for a sum of nonnegative penalties. Every positive
subeffect satisfies the same relative trace bound separately for each
term. No upper bound on the penalty is imposed. -/
namespace MIPStar.Connes.Coinage
open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ} {Y X A : CMatrix d} {w : ℝ}

def low (Y : CMatrix d) (w : ℝ) : CMatrix d := 1 - matrixSpectralCut Y w

theorem proj (h : 0 ≤ Y) (w : ℝ) : IsStarProjection (low Y w) :=
  (matrixSpectralCut_isStarProjection h.isSelfAdjoint.isHermitian _).one_sub

theorem missed (h : 0 ≤ Y) (hw : 0 < w) : w • (1-low Y w) ≤ Y := by
  rw [low,sub_sub_cancel]
  exact Refine.cut_scale h hw

theorem low_mul (h : 0 ≤ Y) (w : ℝ) : Y * low Y w ≤ w • low Y w := by
  have h₀ (x : ℝ) (_ : x ∈ spectrum ℝ Y) :
      x*(1-spectralStep w x) ≤ w*(1-spectralStep w x) := by
    by_cases hx : w ≤ x
    · simp [spectralStep,hx]
    simpa [spectralStep,hx] using (le_of_not_ge hx)
  have he := cfc_mono (a := Y) h₀ (Y.finite_real_spectrum.continuousOn _)
    (Y.finite_real_spectrum.continuousOn _)
  rw [cfc_const_mul _ _ Y (Y.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_const (1 : ℝ) Y h.isSelfAdjoint,map_one,cfc_id' ℝ Y h.isSelfAdjoint] at he
  exact he

theorem mul_low (h : 0 ≤ Y) (w : ℝ) : low Y w * Y ≤ w • low Y w := by
  have h₀ (x : ℝ) (_ : x ∈ spectrum ℝ Y) :
      (1-spectralStep w x)*x ≤ w*(1-spectralStep w x) := by
    by_cases hx : w ≤ x
    · simp [spectralStep,hx]
    simpa [spectralStep,hx] using (le_of_not_ge hx)
  have he := cfc_mono (a := Y) h₀ (Y.finite_real_spectrum.continuousOn _)
    (Y.finite_real_spectrum.continuousOn _)
  rw [cfc_const_mul _ _ Y (Y.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_const (1 : ℝ) Y h.isSelfAdjoint,map_one,cfc_id' ℝ Y h.isSelfAdjoint] at he
  exact he

theorem penalty (h : 0 ≤ Y) (ha : A ≤ Y) (hx : 0 ≤ X) (hl : X ≤ low Y w) :
    (normalizedTrace (X*A)).re ≤ w*(normalizedTrace X).re := by
  have hi := normalizedTrace_mul_re_mono hx (mul_low h w)
  rw [←mul_assoc,Survey.supported (proj h w) hx hl,mul_smul_comm,
    Survey.supported (proj h w) hx hl,normalizedTrace_real_smul] at hi
  exact (normalizedTrace_mul_re_mono hx ha).trans hi

end
end MIPStar.Connes.Coinage

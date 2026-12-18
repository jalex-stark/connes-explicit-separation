module

public import Connes.MatrixSupport.Trace
public import Connes.Ramp.Round
public import Connes.Gauge.Kadison

/-!
# One-sided coverage at a high cut

If Q is a high cut of A in [0,1] at level at most 1−m, then
A−Q ≤ (A−A²)/m. Propagate the previous positive-part deficit
through the positive unital trace-preserving channel first. This
charges the variance linearly in the new coverage estimate.
-/

@[expose] public section
namespace MIPStar.Connes.Radius
open MIPStar.Connes.MatrixSupport

open AltPort
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β m t : ℝ}
variable {X : CMatrix d}

theorem shortfall (hx : 0 ≤ X) (hu : X ≤ 1) (hm : 0 < m) (ht : t ≤ 1-m) :
    X - matrixSpectralCut X t ≤ m⁻¹ • (X-X*X) := by
  have he (x : ℝ) (h : x ∈ spectrum ℝ X) :
      x - spectralStep t x ≤ m⁻¹ * (x-x*x) := by
    have h₀ := spectrum_nonneg_of_nonneg hx h
    have h₁ := (CFC.le_one_iff (R := ℝ) X hx.isSelfAdjoint).mp hu x h
    by_cases hl : t ≤ x
    · rw [spectralStep,if_pos hl]
      exact (sub_nonpos.mpr h₁).trans (mul_nonneg (inv_nonneg.mpr hm.le)
        (sub_nonneg.mpr (mul_le_of_le_one_right h₀ h₁)))
    rw [spectralStep,if_neg hl,sub_zero,le_inv_mul_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left ((not_le.mp hl).le.trans ht) h₀]
  have hh := cfc_mono (a := X) he (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)
  rw [cfc_const_mul _ _ X (X.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ X (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ X (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ X hx.isSelfAdjoint] at hh
  exact hh

theorem trace_cut (hx : 0 ≤ X) (hu : X ≤ 1) (hm : 0 < m) (ht : t ≤ 1-m) :
    (normalizedTrace (X - matrixSpectralCut X t)⁺).re ≤
      m⁻¹ * (normalizedTrace (X-X*X)).re := by
  have hz := smul_nonneg (inv_nonneg.mpr hm.le) (sub_nonneg.mpr (FineCut.contract_square hx hu))
  have hp := matrixSpectralCut_isStarProjection hx.isSelfAdjoint.isHermitian t
  have hh := normalizedTrace_posPart_mono (hx.isSelfAdjoint.sub hp.isSelfAdjoint)
    hz.isSelfAdjoint (shortfall hx hu hm ht)
  rwa [(CFC.posPart_eq_self _).mpr hz,normalizedTrace_real_smul] at hh

theorem variance (c : Channel U β) (hp : IsStarProjection X) :
    (normalizedTrace (c.symm X - c.symm X * c.symm X)).re ≤ 2*c.variance X := by
  have hh := sq_nonneg (hsNorm (X - c.symm X))
  rw [hsNorm_sub_sq_selfAdjoint hp.isSelfAdjoint (c.symm_pos hp.nonneg).isSelfAdjoint,
    hp.isIdempotentElem.eq] at hh
  rw [normalizedTrace_sub,Complex.sub_re,c.symm_trace,Channel.variance,hp.isIdempotentElem.eq]
  linarith only [hh]

theorem preserved (c : Channel U β) (hx : IsSelfAdjoint X) :
    (normalizedTrace (c.symm X)⁺).re ≤ (normalizedTrace X⁺).re := by
  have hl : X ≤ X⁺ :=
    (CFC.posPart_sub_negPart X hx).symm.le.trans (sub_le_self _ (CFC.negPart_nonneg X))
  have hy := c.symm_pos (CFC.posPart_nonneg X)
  have hp := (Gauge.Preserves.mk c.symm_one (fun _ h => c.symm_pos h)
    c.symm_trace).selfadjoint hx
  have hh := normalizedTrace_posPart_mono hp hy.isSelfAdjoint (c.symm_mono hl)
  rwa [(CFC.posPart_eq_self _).mpr hy,c.symm_trace] at hh

theorem common (c : Channel U β) (P : Fin n → CMatrix d) (hp : ∀ i, IsStarProjection (P i))
    (hm : 0 < m) (ht : t ≤ 1-m) :
    (normalizedTrace (1-∑ i, matrixSpectralCut (c.symm (P i)) t : CMatrix d)⁺).re ≤
      (normalizedTrace (1-∑ i, P i : CMatrix d)⁺).re + m⁻¹ * (2*∑ i, c.variance (P i)) := by
  let Q := fun i => matrixSpectralCut (c.symm (P i)) t
  let R := fun i => c.symm (P i) - Q i
  let Y := 1-∑ i, P i
  have hy : IsSelfAdjoint Y := by
    unfold Y
    exact (IsStarProjection.one (R := CMatrix d)).isSelfAdjoint.sub
      (isSelfAdjoint_sum _ fun i _ => (hp i).isSelfAdjoint)
  have hc := (Gauge.Preserves.mk c.symm_one (fun _ h => c.symm_pos h) c.symm_trace).selfadjoint hy
  have hr (i) : IsSelfAdjoint (R i) :=
    (c.symm_pos (hp i).nonneg).isSelfAdjoint.sub
      (matrixSpectralCut_isStarProjection (c.symm_pos (hp i).nonneg).isSelfAdjoint.isHermitian t).isSelfAdjoint
  have hz : 1-∑ i, Q i = c.symm Y + ∑ i, R i := by
    unfold R Y
    rw [map_sub,c.symm_one,map_sum,Finset.sum_sub_distrib]
    abel
  change (normalizedTrace (1-∑ i, Q i : CMatrix d)⁺).re ≤ _
  rw [hz]
  refine (normalizedTrace_posPart_add_le hc (isSelfAdjoint_sum _ fun i _ => hr i)).trans
    (add_le_add (preserved c hy) ((normalizedTrace_posPart_sum_le Finset.univ R (fun i _ => hr i)).trans ?_))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (trace_cut (c.symm_pos (hp i).nonneg)
    (c.symm_le_one (hp i).le_one) hm ht).trans
      (mul_le_mul_of_nonneg_left (variance c (hp i)) (inv_nonneg.mpr hm.le))

end MIPStar.Connes.Radius

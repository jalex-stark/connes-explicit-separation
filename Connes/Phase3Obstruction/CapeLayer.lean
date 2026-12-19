import Connes.Phase3Obstruction.BriskShade

/-! Integrate a positive linear charge over all positive thresholds of a
positive matrix. This is the linear-threshold version of Weighted.layer.
The scalar spectral step formulas are those of Gao–Yu–Zhi via AltPort. -/
namespace MIPStar.Connes.Phase3Obstruction.Cape
open AltPort Weighted Matrix MeasureTheory
open Set (Ioi Ioc)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 750000
variable {d : ℕ} {X : CMatrix d} {k : ℝ}

theorem layer (p : CMatrix d →ₗ[ℝ] ℝ) (hx : 0 ≤ X) :
    IntegrableOn (fun s => p (matrixSpectralCut X s)) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), p (matrixSpectralCut X s)) = p X := by
  have b := Matrix.nonneg_iff_posSemidef.mp hx
  have h := b.isHermitian
  let v := p.comp (((matrixUnitaryConjugation h.eigenvectorUnitary).restrictScalars ℝ).comp
    (realDiagonal d))
  let w (i : Fin d) := v (fun j => if i = j then 1 else 0)
  have ev (f : ℝ → ℝ) : p (cfc f X) = ∑ i, f (h.eigenvalues i) * w i := by
    rw [matrix_cfc_conjugate h]
    exact expand_values v (fun i => f (h.eigenvalues i))
  have hp (s) : p (matrixSpectralCut X s) = ∑ i, spectralStep s (h.eigenvalues i) * w i :=
    ev (spectralStep s)
  have hc : p X = ∑ i, h.eigenvalues i * w i := by
    have e := ev (fun t => t)
    rwa [show cfc (fun t : ℝ => t) X = X by exact cfc_id ℝ X] at e
  have hi (i : Fin d) : IntegrableOn (fun s => spectralStep s (h.eigenvalues i) * w i) (Ioi (0:ℝ)) := by
    have a := spectralStep_square_integrableOn (Real.sqrt (h.eigenvalues i))
    rw [Real.sq_sqrt (b.eigenvalues_nonneg i)] at a
    exact a.mul_const _
  have he (i : Fin d) : (∫ s in Ioi (0:ℝ), spectralStep s (h.eigenvalues i)) = h.eigenvalues i := by
    have a := spectralStep_square_integral (Real.sqrt (h.eigenvalues i))
    rwa [Real.sq_sqrt (b.eigenvalues_nonneg i)] at a
  simp only [hp,hc]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp only [integral_mul_const,he]

theorem segment (p : CMatrix d →ₗ[ℝ] ℝ) (hp : ∀ Y, 0 ≤ Y → 0 ≤ p Y)
    (hx : 0 ≤ X) :
    IntervalIntegrable (fun s => p (matrixSpectralCut X s)) volume (1/100) (99/100) ∧
    (∫ s in (1/100:ℝ)..99/100, p (matrixSpectralCut X s)) ≤ p X := by
  obtain ⟨hi,he⟩ := layer p hx
  have i : Ioc (1/100:ℝ) (99/100) ⊆ Ioi (0:ℝ) :=
    fun _ h => lt_trans (by norm_num) h.1
  have a : (1/100:ℝ) ≤ 99/100 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le a,intervalIntegral.integral_of_le a,←he]
  refine ⟨hi.mono_set i, setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall i)⟩
  exact Filter.Eventually.of_forall fun t => hp _ (matrixSpectralCut_isStarProjection
    hx.isSelfAdjoint.isHermitian t).nonneg

#print axioms segment
end MIPStar.Connes.Phase3Obstruction.Cape

module

public import Connes.Wide.Schedule
public import Connes.GyzInterface

@[expose] public section
/-! An endpoint bound for a resolvent and an independent low cut. -/

namespace MIPStar.Connes.Wide

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {S : CMatrix d} {γ : ℝ}

theorem endpoint (hg : 0 < γ) (hs : 0 ≤ S) :
    lam γ • matrixPositiveResolvent (lam γ) S ≤
      matrixClosedLowSpectralCut S (1/1024) + (γ/4) • (1 : CMatrix d) := by
  have he : cfc (fun t : ℝ => (if 0 ≤ t ∧ t ≤ 1/1024 then 1 else 0) + γ/4) S =
      matrixClosedLowSpectralCut S (1/1024) + (γ/4) • (1 : CMatrix d) := by
    rw [cfc_add_const (γ/4) _ S (S.finite_real_spectrum.continuousOn _) hs.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
    rfl
  rw [← he,matrixPositiveResolvent,
    ← cfc_const_mul (lam γ) (fun t : ℝ => (lam γ+t)⁻¹) S (S.finite_real_spectrum.continuousOn _)]
  apply cfc_mono _ (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _)
  intro x hx
  have hx₀ := spectrum_nonneg_of_nonneg hs hx
  have hl : 0 < lam γ := mul_pos hg (by norm_num)
  rw [←div_eq_mul_inv]
  by_cases ht : x ≤ 1/1024
  · rw [ite_eq_left ⟨hx₀,ht⟩]
    exact (div_le_one_of_le₀ (le_add_of_nonneg_right hx₀)
      (add_nonneg hl.le hx₀)).trans (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right (fun h => ht h.2),zero_add,div_le_iff₀ (add_pos_of_pos_of_nonneg hl hx₀)]
  have hi : (1/1024:ℝ) ≤ lam γ+x := by linarith only [hl,not_le.mp ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (div_nonneg hg.le (by norm_num)))
  unfold lam
  linarith only [hg]

end MIPStar.Connes.Wide

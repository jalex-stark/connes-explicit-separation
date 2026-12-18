module

public import Connes.Weighted.Price
public import Connes.GyzInterface

@[expose] public section
/-! Linear functionals on the square spectral layers. This extends the
weighted squared-norm calculation in Gao–Yu–Zhi, ThomGame/Analysis/
MatrixSquareSpectralLayerCake.lean, revision
714041680d5a7125d0f475d63241e433fce65713. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Matrix MeasureTheory
open Set (Ioi)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section
variable {d : ℕ} {D : CMatrix d}

def realDiagonal (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] CMatrix d where
  toFun f := diagonal (fun i => (f i : ℂ))
  map_add' f g := by simp only [Pi.add_apply, Complex.ofReal_add, diagonal_add]
  map_smul' r f := by
    change diagonal _ = r • diagonal _
    rw [← diagonal_smul]
    apply congrArg Matrix.diagonal
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]

theorem expand_values (p : (Fin d → ℝ) →ₗ[ℝ] ℝ) (f : Fin d → ℝ) :
    p f = ∑ i, f i * p (fun j => if i = j then 1 else 0) := by
  have h : ∑ i, f i • (fun j => if i = j then (1:ℝ) else 0) = f := by
    funext j
    simp [Finset.sum_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg p h).symm

theorem layer (p : CMatrix d →ₗ[ℝ] ℝ) (h : IsHermitian D) :
    IntegrableOn (fun s => p (matrixSquareSpectralCut D s)) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), p (matrixSquareSpectralCut D s)) = p (D^2) := by
  let v := p.comp (((matrixUnitaryConjugation h.eigenvectorUnitary).restrictScalars ℝ).comp
    (realDiagonal d))
  let w (i : Fin d) := v (fun j => if i = j then 1 else 0)
  have ev (f : ℝ → ℝ) : p (cfc f D) = ∑ i, f (h.eigenvalues i) * w i := by
    rw [matrix_cfc_conjugate h]
    exact expand_values v (fun i => f (h.eigenvalues i))
  have hp (s) : p (matrixSquareSpectralCut D s) =
      ∑ i, spectralStep s (h.eigenvalues i ^ 2) * w i :=
    ev (fun t => spectralStep s (t^2))
  have hc : p (D^2) = ∑ i, h.eigenvalues i ^ 2 * w i := by
    have e := ev (fun t => t^2)
    rwa [cfc_pow_id (R:=ℝ) D 2 h.isSelfAdjoint] at e
  have hi (i : Fin d) : IntegrableOn
      (fun s => spectralStep s (h.eigenvalues i ^ 2) * w i) (Ioi (0:ℝ)) :=
    (spectralStep_square_integrableOn _).mul_const _
  simp only [hp, hc]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i), ?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp only [integral_mul_const, spectralStep_square_integral]

#print axioms layer
end
end MIPStar.Connes.Weighted

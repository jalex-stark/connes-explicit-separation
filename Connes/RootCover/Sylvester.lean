module

public import Connes.SmoothCover.Family
public import Connes.GyzInterface

@[expose] public section
/-!
# Anticommutator inversion on a commutator

In the eigenbasis of a positive D the right hand side has zero
entries wherever the sum of the corresponding eigenvalues vanishes.
This argument includes singular D without regularization.
-/
namespace MIPStar.Connes.RootCover

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} {D U E : CMatrix d}

theorem scalar (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (u : ℂ) :
    let e := (u*y - x*u) / (x+y : ℂ)
    x*e + e*y = u*y - x*u := by
  dsimp only
  by_cases h : x+y = 0
  · have h₁ : x = 0 := by linarith only [h,hx,hy]
    have h₂ : y = 0 := by linarith only [h,hx,hy]
    simp [h₁,h₂]
  have hh : (x+y : ℂ) ≠ 0 := by exact_mod_cast h
  field_simp

theorem diagonal (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (V : CMatrix d) :
    let A := Matrix.diagonal (fun i => (x i : ℂ))
    ∃ E : CMatrix d, A*E + E*A = V*A - A*V := by
  refine ⟨Matrix.of fun i j => (V i j*x j - x i*V i j) / (x i + x j : ℂ),?_⟩
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  exact scalar _ _ (hx i) (hx j) (V i j)

theorem solve (hD : 0 ≤ D) (V : CMatrix d) :
    ∃ E : CMatrix d, D*E + E*D = V*D - D*V := by
  let p := Matrix.nonneg_iff_posSemidef.mp hD
  let W := p.isHermitian.eigenvectorUnitary
  let A := Matrix.diagonal (fun i => (p.isHermitian.eigenvalues i : ℂ))
  have he : matrixUnitaryConjugation W A = D := p.isHermitian.spectral_theorem.symm
  have hv : matrixUnitaryConjugation W (matrixUnitaryConjugation W⁻¹ V) = V := by
    simpa only [inv_inv] using matrixUnitaryConjugation_inv W⁻¹ V
  obtain ⟨E,h⟩ := diagonal _ p.eigenvalues_nonneg (matrixUnitaryConjugation W⁻¹ V)
  change A * E + E * A = matrixUnitaryConjugation W⁻¹ V * A - A * matrixUnitaryConjugation W⁻¹ V at h
  refine ⟨matrixUnitaryConjugation W E,?_⟩
  simpa only [map_add,map_sub,matrixUnitaryConjugation_mul,he,hv] using
    congrArg (matrixUnitaryConjugation W) h

theorem sylvester (hD : 0 ≤ D) (hu : IsSelfAdjoint U) :
    ∃ E : CMatrix d, star E = -E ∧ D*E + E*D = U*D - D*U := by
  obtain ⟨A,h⟩ := solve hD U
  have ha := congrArg star h
  simp only [star_add,star_sub,star_mul,hu.star_eq,hD.isSelfAdjoint.star_eq] at ha
  refine ⟨(1/2 : ℝ) • (A - star A),?_,?_⟩
  · rw [star_smul,star_trivial,star_sub,star_star,← smul_neg,neg_sub]
  rw [mul_smul_comm,smul_mul_assoc,←smul_add,mul_sub,sub_mul,
    show D*A-D*star A+(A*D-star A*D)=D*A+A*D-(star A*D+D*star A) by abel,h,ha]
  module

end
end MIPStar.Connes.RootCover

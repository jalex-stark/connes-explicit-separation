module

public import Connes.MatrixSupport.Variation
public import Connes.MatrixSupport.Spectral
public import Connes.GyzInterface

/-! Spectral resolution into rank-one projections, for the positive-map
and coarea arguments. -/

@[expose] public section
namespace MIPStar.Connes.Gauge
open MIPStar.Connes.MatrixSupport

open AltPort
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {X : CMatrix d}

noncomputable abbrev face (V : UnitaryMatrix d) (i : Fin d) := matrixBasisProjection V {i}

noncomputable def combine (V : UnitaryMatrix d) (a : Fin d → ℝ) : CMatrix d :=
  ∑ i, a i • face V i

theorem proj (V : UnitaryMatrix d) (i : Fin d) : IsStarProjection (face V i) :=
  matrixBasisProjection_isStarProjection _ _

theorem trace_face (V : UnitaryMatrix d) (i : Fin d) :
    (normalizedTrace (face V i)).re = 1 / (d:ℝ) := by
  rw [matrixProjection_trace_eq_rank (proj V i)]
  simp only [face,matrixBasisProjection_rank,Finset.card_singleton,Nat.cast_one]

theorem combine_eq (V : UnitaryMatrix d) (a : Fin d → ℝ) :
    combine V a = matrixUnitaryConjugation V (Matrix.diagonal fun i => (a i:ℂ)) := by
  unfold combine face
  simp only [matrixBasisProjection_eq_cut_diagonal,←Complex.coe_smul,←map_smul,←map_sum]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply,finiteCutVector,apply_ite]
  simp [Matrix.sum_apply,h]

theorem total (V : UnitaryMatrix d) : (∑ i, face V i) = 1 := by
  have he := combine_eq V (fun _ => 1)
  simpa only [combine,one_smul,Complex.ofReal_one,Matrix.diagonal_one,
    matrixUnitaryConjugation_one] using he

theorem combine_sq (V : UnitaryMatrix d) (a : Fin d → ℝ) :
    combine V a * combine V a = combine V (fun i => a i ^ 2) := by
  rw [combine,Finset.sum_mul,combine]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,(proj V i).isIdempotentElem.eq,smul_smul,pow_two]
  · intro j _ h
    rw [smul_mul_assoc,mul_smul_comm]
    simp only [face,matrixBasisProjection_singleton_orthogonal V h.symm,smul_zero]
  · simp

theorem diagonal (h : IsSelfAdjoint X) :
    combine h.isHermitian.eigenvectorUnitary h.isHermitian.eigenvalues = X :=
  (combine_eq _ _).trans h.isHermitian.spectral_theorem.symm

theorem cfc_eq (h : IsSelfAdjoint X) (f : ℝ → ℝ) :
    cfc f X = combine h.isHermitian.eigenvectorUnitary (fun i => f (h.isHermitian.eigenvalues i)) := by
  rw [combine_eq,h.isHermitian.cfc_eq f]
  rfl

theorem map_combine (V : UnitaryMatrix d) (a : Fin d → ℝ)
    (T : CMatrix d →ₗ[ℂ] CMatrix d) :
    T (combine V a) = ∑ i, a i • T (face V i) := by
  simp only [combine,map_sum,← Complex.coe_smul,map_smul]

end MIPStar.Connes.Gauge

module

public import Connes.Move.Scale
public import Connes.Block.Expectation
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2.md §7. The half cut of the trace expectation is a projection in
the original algebra, including when that algebra has large multiplicities. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m : ℕ} [NeZero m] (D : StarSubalgebra ℂ (CMatrix m))

theorem pair (r : ℕ) (X : CMatrix m) {A : CMatrix m} (ha : A ∈ D) :
    matrixTraceReal r (X*A) = matrixTraceReal r (Block.E D X * A) := by
  rw [scale_trace (d := m) r,scale_trace (d := m) r (Block.E D X * A)]
  congr 1
  rw [matrixTraceReal_mul_comm,matrixTraceReal_mul_comm m (Block.E D X)]
  have he := (Block.E_pair D (Block.mem_adj ha) X).symm
  simpa only [Block.ip,conjTranspose_conjTranspose,Microstate.tr,Fintype.card_fin,
    matrixTraceReal] using he

theorem trace_E (r : ℕ) (X : CMatrix m) :
    matrixTraceReal r (Block.E D X) = matrixTraceReal r X := by
  simpa only [Matrix.mul_one] using (pair D r X D.one_mem).symm

theorem best (r : ℕ) (X : CMatrix m) {A : CMatrix m} (ha : A ∈ D) :
    rectHSNorm r (X - Block.E D X)^2 ≤ rectHSNorm r (X-A)^2 := by
  rw [renorm_sq (d := m) r,renorm_sq (d := m) r (X-A),
    rectHSNorm_eq_hsNorm,rectHSNorm_eq_hsNorm,Crown.hs_sq,Crown.hs_sq]
  exact mul_le_mul_of_nonneg_left (Block.E_best D ha X) (by positivity)

/-- A mean-square estimate simultaneous with a trace error estimate. -/
theorem round (r : ℕ) {P : CMatrix m} (hp : IsStarProjection P)
    {A : CMatrix m} (ha : A ∈ D) :
    ∃ e ∈ D, IsStarProjection e ∧
      rectHSNorm r (P-e)^2 ≤ 2 * rectHSNorm r (P-A)^2 ∧
      |matrixTraceReal r e - matrixTraceReal r P| ≤ 2 * rectHSNorm r (P-A)^2 := by
  let T := Block.E D P
  let e := matrixHalfProjection T
  have ht : T ∈ D := Block.E_mem _ _
  have h0 : 0 ≤ T := Block.E_pos D hp.nonneg
  have h1 : T ≤ 1 := by
    have h := Block.E_pos D hp.one_sub.nonneg
    rw [map_sub,Block.E_one] at h
    exact sub_nonneg.mp h
  have he : e ∈ D := Block.functional_mem D ht h0.isSelfAdjoint _
  have hep : IsStarProjection e := matrixHalfProjection_isStarProjection T
  have h₂ : matrixTraceReal r (T-T*T) = rectHSNorm r (P-T)^2 := by
    rw [rectHSNorm_sub_sq_hermitian r hp.isSelfAdjoint.isHermitian h0.isSelfAdjoint.isHermitian,
      hp.isIdempotentElem.eq,pair D r P ht,matrixTraceReal_sub,trace_E D r P]
    unfold T
    ring
  have h₃ : matrixTraceReal r (P*e) = matrixTraceReal r (T*e) := pair D r P he
  have ht' : matrixTraceReal r T = matrixTraceReal r P := trace_E D r P
  obtain ⟨hup,hdown,hdis⟩ := matrixHalfProjection_order_bounds h0 h1
  have hu := matrixTraceReal_mono r hup
  have hd := matrixTraceReal_mono r hdown
  have hq := matrixTraceReal_mono r hdis
  simp only [matrixTraceReal_real_smul,h₂,matrixTraceReal_sub,matrixTraceReal_add,
    ht'] at hu hd hq
  have hb : rectHSNorm r (P-T)^2 ≤ rectHSNorm r (P-A)^2 := best D r P ha
  refine ⟨e,he,hep,?_,?_⟩
  · rw [rectHSNorm_sub_sq_hermitian r hp.isSelfAdjoint.isHermitian hep.isSelfAdjoint.isHermitian,
      hp.isIdempotentElem.eq,hep.isIdempotentElem.eq,h₃]
    unfold e
    linarith only [hq,hb]
  · unfold e
    rw [abs_le]
    constructor <;> linarith only [hu,hd,hb]

#print axioms round

end
end MIPStar.Connes.Move

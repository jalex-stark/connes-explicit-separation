module

public import Support.HilbertSchmidt
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Operator norm estimates in normalized matrix geometry -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

section OperatorNorm
variable {d : ℕ}

/-- Operator norm for the Euclidean action. -/
noncomputable def matrixOpNorm {d : Nat} (A : CMatrix d) : ℝ := ‖A‖

theorem matrixOpNorm_nonneg (A : CMatrix d) : 0 ≤ matrixOpNorm A :=
  norm_nonneg A

@[simp] theorem matrixOpNorm_zero : matrixOpNorm (0 : CMatrix d) = 0 :=
  norm_zero

@[simp] theorem matrixOpNorm_neg (A : CMatrix d) : matrixOpNorm (-A) = matrixOpNorm A :=
  norm_neg A

theorem matrixOpNorm_add_le (A B : CMatrix d) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B :=
  norm_add_le A B

theorem matrixOpNorm_mul_le (A B : CMatrix d) :
    matrixOpNorm (A * B) ≤ matrixOpNorm A * matrixOpNorm B :=
  norm_mul_le A B

@[simp] theorem matrixOpNorm_smul (c : ℂ) (A : CMatrix d) :
    matrixOpNorm (c • A) = ‖c‖ * matrixOpNorm A :=
  norm_smul c A

@[simp] theorem matrixOpNorm_star (A : CMatrix d) : matrixOpNorm (star A) = matrixOpNorm A :=
  norm_star A

theorem matrixOpNorm_one_le : matrixOpNorm (1 : CMatrix d) ≤ 1 := by
  rcases subsingleton_or_nontrivial (CMatrix d) with h | h
  · rw [Subsingleton.elim (1 : CMatrix d) 0, matrixOpNorm_zero]
    exact zero_le_one
  · exact le_of_eq (norm_one (α := CMatrix d))

theorem matrixOpNorm_unitary_le (U : UnitaryMatrix d) : matrixOpNorm U.val ≤ 1 := by
  rcases subsingleton_or_nontrivial (CMatrix d) with h | h
  · rw [Subsingleton.elim U.val 1]
    exact matrixOpNorm_one_le
  · exact (CStarRing.norm_of_mem_unitary U.property).le

end OperatorNorm

/-- Left multiplication by an operator is bounded on the rectangular Hilbert–Schmidt space. -/
theorem rectHSNorm_mul_le_left {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (r : Nat) (A : Matrix ι ι ℂ) (X : Matrix ι κ ℂ) :
    rectHSNorm r (A * X) ≤ ‖A‖ * rectHSNorm r X := by
  classical
  letI : CStarAlgebra (Matrix ι ι ℂ) := {}
  have gram : Aᴴ * A ≤ ‖A‖ ^ 2 • (1 : Matrix ι ι ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, Matrix.star_eq_conjTranspose] using
      CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := A)
  have h := matrixTraceReal_nonneg r
    ((Matrix.le_iff.mp gram).conjTranspose_mul_mul_same X).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, matrixTraceReal_sub, matrixTraceReal_real_smul] at h
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _)
    (mul_nonneg (norm_nonneg _) (rectHSNorm_nonneg _ _))).mp
  rw [mul_pow, ← matrixTraceReal_gram, ← matrixTraceReal_gram, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact sub_nonneg.mp h

theorem rectHSNorm_mul_le_right {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : Nat) (X : Matrix ι κ ℂ) (A : Matrix κ κ ℂ) :
    rectHSNorm r (X * A) ≤ rectHSNorm r X * ‖A‖ := by
  rw [← rectHSNorm_conjTranspose r (X * A), Matrix.conjTranspose_mul, mul_comm]
  have h : ‖Aᴴ‖ = ‖A‖ := norm_star A
  simpa only [h, rectHSNorm_conjTranspose] using rectHSNorm_mul_le_left r Aᴴ Xᴴ

theorem hsNorm_mul_le_left {d : Nat} (A B : CMatrix d) :
    hsNorm (A * B) ≤ matrixOpNorm A * hsNorm B :=
  rectHSNorm_mul_le_left _ _ _

theorem hsNorm_mul_le_right {d : Nat} (A B : CMatrix d) :
    hsNorm (A * B) ≤ hsNorm A * matrixOpNorm B :=
  rectHSNorm_mul_le_right _ _ _

theorem hsNorm_le_matrixOpNorm {d : Nat} [NeZero d] (A : CMatrix d) :
    hsNorm A ≤ matrixOpNorm A := by
  simpa only [mul_one, hsNorm_one] using hsNorm_mul_le_left A 1

theorem matrix_positive_contraction_mul_self_le_one {d : Nat} {X : CMatrix d}
    (hX : 0 ≤ X) (hX1 : X ≤ 1) : X * X ≤ 1 := by
  letI : CStarAlgebra (CMatrix d) := {}
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg X hX).mpr hX1
  have hx : 0 ≤ X * X := by
    simpa only [hX.isSelfAdjoint.star_eq] using star_mul_self_nonneg X
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hx).mp
  exact (norm_mul_le X X).trans (mul_le_one₀ hn (norm_nonneg _) hn)


/-! ## The normalized matrix Hilbert space -/

/-- A distinct type for the normalized matrix inner product. -/
def FiniteMatrixHilbert (d : Nat) := CMatrix d

section Geometry
variable (d : Nat)

instance finiteMatrixHilbertAddCommGroup : AddCommGroup (FiniteMatrixHilbert d) :=
  inferInstanceAs (AddCommGroup (CMatrix d))

instance finiteMatrixHilbertModule : Module ℂ (FiniteMatrixHilbert d) :=
  inferInstanceAs (Module ℂ (CMatrix d))

/-- Forget the operator geometry, keeping the underlying matrix. -/
def finiteMatrixHilbertEquiv : CMatrix d ≃ₗ[ℂ] FiniteMatrixHilbert d :=
  LinearEquiv.refl ℂ _

instance finiteMatrixHilbertFiniteDimensional : FiniteDimensional ℂ (FiniteMatrixHilbert d) :=
  (finiteMatrixHilbertEquiv d).finiteDimensional

variable [NeZero d]

/-- The matrix inner product from the normalized trace of the Gram product. -/
@[reducible] noncomputable def finiteMatrixHilbertInnerCore :
    InnerProductSpace.Core ℂ (FiniteMatrixHilbert d) where
  inner X Y := normalizedTrace (star ((finiteMatrixHilbertEquiv d).symm X) *
    (finiteMatrixHilbertEquiv d).symm Y)
  conj_inner_symm X Y := by
    change star (normalizedTrace _) = _
    rw [← normalizedTrace_star, star_mul, star_star]
  re_inner_nonneg X := by
    change 0 ≤ (normalizedTrace _).re
    rw [normalizedTrace_gram, Complex.ofReal_re]
    exact sq_nonneg _
  add_left X Y Z := by
    rw [map_add, star_add, add_mul, normalizedTrace_add]
  smul_left X Y z := by
    rw [map_smul, star_smul, smul_mul_assoc, normalizedTrace_smul]
    rfl
  definite X h := by
    rw [normalizedTrace_gram, Complex.ofReal_eq_zero, sq_eq_zero_iff, hsNorm_eq_zero_iff] at h
    exact (map_eq_zero_iff _ (finiteMatrixHilbertEquiv d).symm.injective).mp h

noncomputable instance finiteMatrixHilbertNormedAddCommGroup :
    NormedAddCommGroup (FiniteMatrixHilbert d) :=
  (finiteMatrixHilbertInnerCore d).toNormedAddCommGroup

noncomputable instance finiteMatrixHilbertInnerProductSpace :
    InnerProductSpace ℂ (FiniteMatrixHilbert d) :=
  InnerProductSpace.ofCore (finiteMatrixHilbertInnerCore d).toCore

noncomputable instance finiteMatrixHilbertCompleteSpace :
    CompleteSpace (FiniteMatrixHilbert d) :=
  FiniteDimensional.complete ℂ _

theorem finiteMatrixHilbert_inner (A B : CMatrix d) :
    inner ℂ (finiteMatrixHilbertEquiv d A) (finiteMatrixHilbertEquiv d B) =
      normalizedTrace (star A * B) := rfl

theorem finiteMatrixHilbert_norm (A : CMatrix d) :
    ‖finiteMatrixHilbertEquiv d A‖ = hsNorm A := by
  apply (sq_eq_sq₀ (norm_nonneg _) (hsNorm_nonneg _)).mp
  rw [@norm_sq_eq_re_inner ℂ, finiteMatrixHilbert_inner, normalizedTrace_gram]
  rfl

end Geometry

/-! ## Pairings and mixed norms -/

section Pairing
variable {d : ℕ}

/-- Cauchy–Schwarz for the complex trace pairing. -/
theorem trace_pairing_le [NeZero d] (X Y : CMatrix d) :
    ‖normalizedTrace (star X * Y)‖ ≤ hsNorm X * hsNorm Y := by
  simpa only [finiteMatrixHilbert_inner, finiteMatrixHilbert_norm] using
    norm_inner_le_norm (𝕜 := ℂ) (finiteMatrixHilbertEquiv d X) (finiteMatrixHilbertEquiv d Y)

theorem abs_normalizedTrace_pairing_re_le [NeZero d] (C K : CMatrix d) :
    |(normalizedTrace (star C * K)).re| ≤ hsNorm C * hsNorm K :=
  (Complex.abs_re_le_norm _).trans (trace_pairing_le C K)

theorem norm_normalizedTrace_le_hsNorm [NeZero d] (A : CMatrix d) :
    ‖normalizedTrace A‖ ≤ hsNorm A := by
  simpa only [star_one, one_mul, hsNorm_one] using trace_pairing_le 1 A

theorem norm_normalizedTrace_le_matrixOpNorm [NeZero d] (A : CMatrix d) :
    ‖normalizedTrace A‖ ≤ matrixOpNorm A :=
  (norm_normalizedTrace_le_hsNorm A).trans (hsNorm_le_matrixOpNorm A)

theorem matrix_commutator_star {U F : CMatrix d} (hU : IsSelfAdjoint U) (hF : IsSelfAdjoint F) :
    star (U * F - F * U) = -(U * F - F * U) := by
  rw [star_sub, star_mul, star_mul, hU.star_eq, hF.star_eq, neg_sub]

/-- Reflection through a projection gives a unitary moving its commutator to a preimage
of the commutator map. This avoids estimating the two off-diagonal blocks separately. -/
private theorem commutator_preimage (U : CMatrix d) {F : CMatrix d} (hF : IsStarProjection F) :
    ∃ K, K * F - F * K = U * F - F * U ∧ hsNorm K = hsNorm (U * F - F * U) := by
  let C := U * F - F * U
  have idem : F * F = F := hF.isIdempotentElem
  have balance : C * F + F * C = C := by
    unfold C
    rw [sub_mul, mul_sub, mul_assoc U F F, idem, ← mul_assoc F F, idem, mul_assoc F U F]
    abel
  have corner : F * C * F = 0 := by
    unfold C
    rw [mul_sub, ← mul_assoc F F, idem, sub_mul, mul_assoc F (U * F), mul_assoc U F F,
      idem, mul_assoc F U F, sub_self]
  let R := F + F - 1
  have starR : star R = R := by
    simp only [R, star_sub, star_add, hF.isSelfAdjoint.star_eq, star_one]
  have sqR : R * R = 1 := by
    unfold R
    rw [sub_mul, one_mul, mul_sub, mul_one, add_mul, mul_add, idem]
    abel
  let V : UnitaryMatrix d := ⟨R, by rw [Matrix.mem_unitaryGroup_iff, starR, sqR]⟩
  refine ⟨C * R, ?_, hsNorm_mul_unitary C V⟩
  have rewriteK : C * R = C * F - F * C := by
    rw [show R = F + F - 1 from rfl, mul_sub, mul_add, mul_one]
    have cancel (a b c : CMatrix d) (h : a + b = c) : a + a - c = a - b := by
      rw [← h]
      abel
    exact cancel _ _ _ balance
  rw [rewriteK, sub_mul, mul_sub F (C * F) (F * C), mul_assoc C F F, idem, ← mul_assoc F F, idem,
    corner, ← mul_assoc F C, corner, sub_zero, zero_sub, sub_neg_eq_add]
  exact balance

/-- This estimate even holds for arbitrary outer factors `U` and `D`. -/
theorem commutator_pairing_le [NeZero d] (U D : CMatrix d) {F : CMatrix d}
    (hF : IsStarProjection F) :
    ‖normalizedTrace ((U * F - F * U) * D)‖ ≤
      hsNorm (U * F - F * U) * hsNorm (F * D - D * F) := by
  obtain ⟨K, hcomm, hnorm⟩ := commutator_preimage U hF
  have tr : normalizedTrace (K * (F * D - D * F)) =
      normalizedTrace ((U * F - F * U) * D) := by
    rw [← hcomm, sub_mul, mul_sub, normalizedTrace_sub, normalizedTrace_sub,
      ← mul_assoc K F, ← mul_assoc K D, normalizedTrace_mul_comm (K * D) F, mul_assoc F K]
  have b := trace_pairing_le (star K) (F * D - D * F)
  rw [star_star, tr, Matrix.star_eq_conjTranspose, hsNorm_conjTranspose, hnorm] at b
  exact b

theorem abs_normalizedTrace_commutator_pairing_le [NeZero d] {U F D : CMatrix d}
    (hU : IsSelfAdjoint U) (hF : IsStarProjection F) (hD : IsSelfAdjoint D) :
    |(normalizedTrace ((U * F - F * U) * D)).re| ≤
      hsNorm (U * F - F * U) * hsNorm (F * D - D * F) := by
  have b := commutator_pairing_le (star U) (star D) hF
  rw [hU.star_eq, hD.star_eq] at b
  exact (Complex.abs_re_le_norm _).trans b

end Pairing

section Mixed
variable {d : ℕ} [NeZero d]

/-- A matrix map with operator norm on its source and normalized Hilbert norm on its target. -/
noncomputable def matrixMapToHilbert (F : CMatrix d →ₗ[ℂ] CMatrix d) :
    CMatrix d →L[ℂ] FiniteMatrixHilbert d :=
  ((finiteMatrixHilbertEquiv d).toLinearMap.comp F).toContinuousLinearMap

@[simp] theorem matrixMapToHilbert_apply (F : CMatrix d →ₗ[ℂ] CMatrix d) (X : CMatrix d) :
    matrixMapToHilbert F X = finiteMatrixHilbertEquiv d (F X) :=
  rfl

/-- The induced operator-to-Hilbert–Schmidt norm. -/
noncomputable def matrixMixedNorm (F : CMatrix d →ₗ[ℂ] CMatrix d) : ℝ := ‖matrixMapToHilbert F‖

theorem matrixMixedNorm_nonneg (F : CMatrix d →ₗ[ℂ] CMatrix d) : 0 ≤ matrixMixedNorm F :=
  norm_nonneg (matrixMapToHilbert F)

theorem hsNorm_apply_le_matrixMixedNorm (F : CMatrix d →ₗ[ℂ] CMatrix d) (X : CMatrix d) :
    hsNorm (F X) ≤ matrixMixedNorm F * matrixOpNorm X := by
  rw [← finiteMatrixHilbert_norm d (F X)]
  exact (matrixMapToHilbert F).le_opNorm X

theorem matrixMixedNorm_le (F : CMatrix d →ₗ[ℂ] CMatrix d) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ X, hsNorm (F X) ≤ C * matrixOpNorm X) : matrixMixedNorm F ≤ C := by
  apply (matrixMapToHilbert F).opNorm_le_bound hC
  intro X
  rw [matrixMapToHilbert_apply, finiteMatrixHilbert_norm]
  exact hF X

theorem matrixMixedNorm_le_of_unit_bound (F : CMatrix d →ₗ[ℂ] CMatrix d) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ X, matrixOpNorm X ≤ 1 → hsNorm (F X) ≤ C) : matrixMixedNorm F ≤ C := by
  unfold matrixMixedNorm
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro X hx
  rw [matrixMapToHilbert_apply, finiteMatrixHilbert_norm]
  exact hF X hx.le

theorem exists_matrixMixedNorm_maximizer (F : CMatrix d →ₗ[ℂ] CMatrix d) :
    ∃ X : CMatrix d, matrixOpNorm X ≤ 1 ∧ hsNorm (F X) = matrixMixedNorm F := by
  let L := matrixMapToHilbert F
  let K := Metric.closedBall (0 : CMatrix d) 1
  have inside (X : CMatrix d) : X ∈ K ↔ matrixOpNorm X ≤ 1 := by
    rw [show K = _ from rfl, Metric.mem_closedBall, dist_zero_right]
    rfl
  have ne : K.Nonempty := ⟨0, (inside 0).mpr (by simp)⟩
  obtain ⟨X, hx, best⟩ :=
    (isCompact_closedBall (0 : CMatrix d) 1).exists_isMaxOn ne L.continuous.norm.continuousOn
  refine ⟨X, (inside X).mp hx, le_antisymm ?_ ?_⟩
  · exact (hsNorm_apply_le_matrixMixedNorm F X).trans
      (mul_le_of_le_one_right (matrixMixedNorm_nonneg F) ((inside X).mp hx))
  apply matrixMixedNorm_le_of_unit_bound F _ (hsNorm_nonneg _)
  intro Y hy
  simpa only [L, matrixMapToHilbert_apply, finiteMatrixHilbert_norm] using best ((inside Y).mpr hy)

end Mixed

theorem operator_re_inner_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} (hAB : A ≤ B) (x : H) :
    (inner ℂ x (A x)).re ≤ (inner ℂ x (B x)).re := by
  have h := ((ContinuousLinearMap.le_def A B).mp hAB).inner_nonneg_right x
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, sub_nonneg] at h
  exact (Complex.le_def.mp h).1

theorem positive_operator_apply_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : 0 ≤ A) (K : ℝ) (hK : 0 ≤ K) (hbound : ‖A‖ ≤ K) (x : H) :
    ‖A x‖ ^ 2 ≤ K * (inner ℂ x (A x)).re := by
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  rw [CStarRing.norm_star_mul_self, ← sq] at hbound
  have bound : ‖star T (T x)‖ ≤ Real.sqrt K * ‖T x‖ := by
    apply ((star T).le_opNorm _).trans
    rw [norm_star]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hbound) (norm_nonneg _)
  have sqBound := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bound
  rw [mul_pow, Real.sq_sqrt hK, ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right T x]
    at sqBound
  exact sqBound

/-- Restriction of a bounded operator to an invariant subspace. -/
noncomputable def restrictOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {S : Submodule ℂ H} (h : ∀ x ∈ S, T x ∈ S) : S →L[ℂ] S :=
  (T.comp S.subtypeL).codRestrict S (fun x => h x x.property)

theorem negPart_mem_closed {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : StarSubalgebra ℂ A} [IsClosed (S : Set A)] {a : A} (ha : a ∈ S) (hs : IsSelfAdjoint a) :
    a⁻ ∈ S := by
  rw [CFC.negPart_def, cfcₙ_eq_cfc (hf0 := by simp), cfc_real_eq_complex _ hs]
  exact StarAlgebra.elemental.le_of_mem (by infer_instance) ha (cfc_apply_mem_elemental _ _)

end MIPStar.Connes.MatrixKit

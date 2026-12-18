module

public import Connes.Twins.Amp
public import Connes.Twins.Signs
public import Connes.Restack.Interface

@[expose] public section
/-! FINITE2 §5. The two random signs factor through signed rows of
inclusions. Their row Grams are the original sum of covering projections. -/

namespace MIPStar.Connes.Restack

open ThomGame.Analysis Matrix Finset Refine
open Twins (Index)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m n h : ℕ} {U : Fin h → UnitaryMatrix d} {C : OverlapCover U n}

/-- Isometric embedding into the copies of the initial ambient space. -/
noncomputable def liftJ (R : Pruned C m) : Matrix (Index n d) (Fin m) ℂ :=
  matrixBlockColumn (κ := fun _ : Fin n => Fin d) R.J

theorem liftJ_gram (R : Pruned C m) : (liftJ R)ᴴ * liftJ R = 1 := by
  rw [liftJ, matrixBlockColumn_gram]
  simp only [R.initial, R.sum_one]

theorem liftJ_contract (R : Pruned C m) : ‖liftJ R‖ ≤ 1 := by
  have he : ‖(liftJ R)ᴴ * liftJ R‖ ≤ 1 := by rw [liftJ_gram]; exact matrixOpNorm_one_le
  rw [l2_opNorm_conjTranspose_mul_self] at he
  nlinarith only [he]

theorem liftJ_block (R : Pruned C m) (X : CMatrix m) (i j : Fin n) :
    Twins.block (liftJ R * X * (liftJ R)ᴴ) i j = R.J i * X * (R.J j)ᴴ := rfl

theorem inclusion_support (R : Pruned C m) (i : Fin n) : R.J i * R.E i = R.J i := by
  rw [← R.initial]
  apply matrixPartialIsometry_mul_initial
  rw [R.initial]
  exact R.projection i

theorem inclusion_cross (R : Pruned C m) {i j : Fin n} (hij : i ≠ j) :
    R.J i * (R.J j)ᴴ = 0 := by
  have he : R.E j * (R.J j)ᴴ = (R.J j)ᴴ := by
    simpa only [conjTranspose_mul, (R.projection j).isSelfAdjoint.isHermitian.eq] using
      congrArg Matrix.conjTranspose (inclusion_support R j)
  calc
    _ = R.J i * (R.E i * R.E j) * (R.J j)ᴴ := by
      rw [← Matrix.mul_assoc, inclusion_support, Matrix.mul_assoc, he]
    _ = 0 := by rw [R.orthogonal hij, Matrix.mul_zero, Matrix.zero_mul]

theorem signed_gram (R : Pruned C m) (ε : Fin n → Bool) :
    finiteSignSum R.J ε * (finiteSignSum R.J ε)ᴴ = ∑ i, C.Q i := by
  simp only [finiteSignSum, conjTranspose_sum, conjTranspose_smul, star_trivial]
  rw [Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, finiteSign_sq, one_smul, R.final]
  · intro j _ hji
    rw [Matrix.smul_mul, Matrix.mul_smul, inclusion_cross R hji.symm, smul_zero, smul_zero]
  · simp

theorem signed_norm (R : Pruned C m) (ε : Fin n → Bool) :
    ‖finiteSignSum R.J ε‖^2 ≤ ((1 / 2 : ℝ)^59)⁻¹ := by
  have hp : 0 ≤ ∑ i, C.Q i := sum_nonneg fun i _ => (C.proj i).nonneg
  have hb := (CStarAlgebra.norm_le_iff_le_algebraMap (∑ i, C.Q i)
    (show 0 ≤ ((1 / 2 : ℝ)^59)⁻¹ by positivity) hp).mpr
      (by rw [Algebra.algebraMap_eq_smul_one]; exact C.sum_le)
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (finiteSignSum R.J ε)ᴴ
  rw [conjTranspose_conjTranspose, signed_gram, l2_opNorm_conjTranspose, ← pow_two] at he
  rwa [← he]

theorem signed_action (R : Pruned C m) (X : CMatrix m) (δ ε : Fin n → Bool) :
    finiteSignSum (fun i => finiteSignSum
        (Twins.block (liftJ R * X * (liftJ R)ᴴ) i) δ) ε =
      finiteSignSum R.J ε * X * (finiteSignSum R.J δ)ᴴ := by
  simp only [finiteSignSum, liftJ_block, conjTranspose_sum, conjTranspose_smul, star_trivial]
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sum]
  simp only [Matrix.mul_smul]

theorem signed_bound (R : Pruned C m) (X : CMatrix m) (hx : matrixOpNorm X ≤ 1)
    (δ ε : Fin n → Bool) :
    matrixOpNorm (finiteSignSum (fun i => finiteSignSum
      (Twins.block (liftJ R * X * (liftJ R)ᴴ) i) δ) ε) ≤ ((1 / 2 : ℝ)^59)⁻¹ := by
  rw [signed_action, matrixOpNorm]
  have he : ‖finiteSignSum R.J ε * X‖ ≤ ‖finiteSignSum R.J ε‖ :=
    (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_one _))
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  linarith only [signed_norm R δ, signed_norm R ε,
    sq_nonneg (‖finiteSignSum R.J δ‖ - ‖finiteSignSum R.J ε‖)]

#print axioms liftJ_gram
#print axioms signed_gram
#print axioms signed_bound

end MIPStar.Connes.Restack

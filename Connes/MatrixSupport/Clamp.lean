module

public import Connes.MatrixSupport.Spectral

/-!
# Truncating rectangular intertwiners

The clamp has the meaning used by Gao, Yu and Zhi in MatrixSingularValueClamp.
For its energy bound we put the two unitaries into one block diagonal matrix
and apply MatrixKit's spectral difference bound to a single commutator.
This works even when the input has a kernel or the two dimensions differ.
-/

@[expose] public section
namespace MIPStar.Connes.MatrixSupport

open AltPort Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Cap each singular value at one, without taking the inverse of the input. -/
noncomputable def matrixRectClamp (X : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  X * cfc (fun t : ℝ => (max t 1)⁻¹) (matrixRectAbs X)

theorem matrixRectAbs_mul_clampMultiplier (X : Matrix ι κ ℂ) :
    matrixRectAbs X * cfc (fun t : ℝ => (max t 1)⁻¹) (matrixRectAbs X) =
      cfc (fun t : ℝ => min t 1) (matrixRectAbs X) := by
  let A := matrixRectAbs X
  have h := (matrixRectAbs_isHermitian X).isSelfAdjoint
  conv_lhs => lhs; rw [← cfc_id' ℝ _ h]
  rw [← cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro t _
  rcases le_total t 1 with b | b
  · simp [b]
  · simp [b, (zero_lt_one.trans_le b).ne']

theorem matrixRectClamp_abs (X : Matrix ι κ ℂ) :
    matrixRectAbs (matrixRectClamp X) = cfc (fun t : ℝ => min t 1) (matrixRectAbs X) := by
  let B := cfc (fun t : ℝ => min t 1) (matrixRectAbs X)
  have pos : 0 ≤ B := cfc_nonneg fun _ hx => le_min
    (spectrum_nonneg_of_nonneg (matrixRectAbs_nonneg X) hx) zero_le_one
  have eq : Bᴴ * B = (matrixRectClamp X)ᴴ * matrixRectClamp X := by
    unfold B matrixRectClamp
    rw [← matrixRectAbs_mul_clampMultiplier, conjTranspose_mul, conjTranspose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixRectAbs X)ᴴ,
      (matrixRectAbs_isHermitian X).eq, matrixRectAbs_mul_self, Matrix.mul_assoc]
  rw [pos.isSelfAdjoint.isHermitian.eq] at eq
  exact (CFC.sqrt_eq_iff _ B (Matrix.posSemidef_conjTranspose_mul_self _).nonneg pos).mpr eq

theorem matrixRectClamp_gram_le_one (X : Matrix ι κ ℂ) :
    (matrixRectClamp X)ᴴ * matrixRectClamp X ≤ 1 := by
  rw [← matrixRectAbs_mul_self, matrixRectClamp_abs]
  let A := matrixRectAbs X
  rw [← cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  apply cfc_le_one
  exact fun t ht => mul_le_one₀ (min_le_right _ _)
    (le_min (spectrum_nonneg_of_nonneg (matrixRectAbs_nonneg X) ht) zero_le_one)
    (min_le_right _ _)

theorem matrixRectClamp_conjTranspose (X : Matrix ι κ ℂ) :
    matrixRectClamp Xᴴ = (matrixRectClamp X)ᴴ := by
  have adj : IsSelfAdjoint (cfc (fun t : ℝ => (max t 1)⁻¹) (matrixRectAbs X)) :=
    cfc_predicate _ _
  have h := matrixRectAbs_intertwine Xᴴ
  rw [conjTranspose_conjTranspose] at h
  rw [matrixRectClamp, matrixRectClamp, conjTranspose_mul, adj.isHermitian.eq,
    matrix_cfc_intertwine (matrixRectAbs_isHermitian X) (matrixRectAbs_isHermitian Xᴴ) _ _ h]

private theorem clamp_scalar (x : ℝ) : x * (max |x| 1)⁻¹ = realNormClamp 1 x := by
  unfold realNormClamp
  rcases le_or_gt |x| 1 with h | h
  · obtain ⟨lo, hi⟩ := abs_le.mp h
    rw [max_eq_right h, inv_one, mul_one, min_eq_right hi, max_eq_right lo]
  rw [max_eq_left h.le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    rw [min_eq_left h.le, mul_inv_cancel₀ (zero_lt_one.trans h).ne']
    norm_num
  rw [abs_of_nonpos hx] at h ⊢
  rw [min_eq_right (hx.trans zero_le_one), max_eq_left (by linarith), inv_neg, mul_neg,
    mul_inv_cancel₀ (by linarith)]

private theorem clamp_block (X : Matrix ι κ ℂ) :
    cfc (realNormClamp 1) (matrixSelfAdjointDilation X) =
      matrixSelfAdjointDilation (matrixRectClamp X) := by
  let D := matrixSelfAdjointDilation X
  let f := fun x : ℝ => (max x 1)⁻¹
  have hd := (matrixSelfAdjointDilation_isHermitian X).isSelfAdjoint
  have repr : cfc (realNormClamp 1) D = D * cfc f (cfc (abs : ℝ → ℝ) D) := by
    rw [← cfc_comp f abs D hd ((D.finite_real_spectrum.image _).continuousOn _)
      (D.finite_real_spectrum.continuousOn _)]
    conv_rhs => lhs; rw [← cfc_id' ℝ D hd]
    rw [← cfc_mul _ _ _ (D.finite_real_spectrum.continuousOn _)
      (D.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ => (clamp_scalar x).symm
  rw [repr, matrixSelfAdjointDilation_cfc_abs,
    matrix_cfc_blockDiagonal (matrixRectAbs_isHermitian Xᴴ) (matrixRectAbs_isHermitian X)]
  simp only [D, matrixSelfAdjointDilation, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, ← matrixRectClamp_conjTranspose]
  rfl

/-- The off-diagonal blocks of the commutator are adjoints up to unitary factors. -/
private theorem block_cost (r : ℕ) (U : unitaryGroup κ ℂ) (V : unitaryGroup ι ℂ)
    (X : Matrix ι κ ℂ) :
    let W := fromBlocks V.val 0 0 U.val
    let D := matrixSelfAdjointDilation X
    rectHSNorm r (D * W - W * D)^2 = 2 * rectHSNorm r (V.val * X - X * U.val)^2 := by
  dsimp only
  have hu : U.val * U.valᴴ = 1 := U.prop.2
  have hv : V.valᴴ * V.val = 1 := V.prop.1
  have bot : Xᴴ * V.val - U.val * Xᴴ = U.val * (X * U.val - V.val * X)ᴴ * V.val := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_assoc U.val U.valᴴ, hu, Matrix.one_mul,
      Matrix.mul_assoc U.val (Xᴴ * V.valᴴ), Matrix.mul_assoc Xᴴ, hv, Matrix.mul_one]
  simp only [matrixSelfAdjointDilation, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, rectHSNorm_fromBlocks_sq, bot, rectHSNorm_two_unitaries,
    rectHSNorm_conjTranspose, rectHSNorm_sub_comm, rectHSNorm_zero, rectHSNorm_zero]
  rw [← sub_eq_add_neg]
  ring

/-- Clipping a rectangular map cannot increase its intertwining energy. -/
theorem matrixIntertwiningEnergy_clamp_le {h : ℕ} (r : ℕ)
    (U : Fin h → unitaryGroup κ ℂ) (V : Fin h → unitaryGroup ι ℂ) (X : Matrix ι κ ℂ) :
    matrixIntertwiningEnergy r U V (matrixRectClamp X) ≤ matrixIntertwiningEnergy r U V X := by
  apply mul_le_mul_of_nonneg_left _ (lazyMarkovWeight_nonneg h)
  refine Finset.sum_le_sum fun j _ => ?_
  have hd := matrixSelfAdjointDilation_isHermitian X
  have op := rectHSNorm_cfc_intertwiner_le_of_spectral_bound r hd hd
    (realNormClamp 1) (realNormClamp 1) zero_le_one
    (fun i k => by rw [one_mul]; exact clamp_dist 1 _ _)
    (fromBlocks (V j).val 0 0 (U j).val)
  rw [clamp_block, one_mul] at op
  have sq := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) op 2
  rw [block_cost, block_cost] at sq
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp sq

end MIPStar.Connes.MatrixSupport

module

public import Connes.Rim.Bridge

@[expose] public section
/-!
# Tensor amplification of a UCP smoother on a stacked column

Use two sign sums as in TerminalRows and Frontier.Normal. The
coverage estimate plays no role in these inequalities.
-/

namespace MIPStar.Connes.Rim

open ThomGame.Analysis Matrix Finset
open Twins (Full liftAction amp amp_norm_le norm_blocks energy_blocks block_sub block_amp
  two_signs)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m n h : ℕ} {U : Fin h → UnitaryMatrix d} {Q : Fin n → CMatrix d}

variable {M : ℝ} (hm : 0 < M) (hu : ∑ i, Q i ≤ M • (1:CMatrix d))
include hm hu

theorem signed_norm (R : Stack.Column U Q m) (ε : Fin n → Bool) :
    ‖finiteSignSum R.J ε‖^2 ≤ M := by
  have hp : 0 ≤ ∑ i, Q i := by
    rw [← R.gram]
    exact (Matrix.posSemidef_conjTranspose_mul_self R.T).nonneg
  have hb := (CStarAlgebra.norm_le_iff_le_algebraMap (∑ i, Q i)
    (show 0 ≤ M from hm.le) hp).mpr
      (by rw [Algebra.algebraMap_eq_smul_one]; exact hu)
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (finiteSignSum R.J ε)ᴴ
  rw [conjTranspose_conjTranspose, signed_gram, l2_opNorm_conjTranspose, ← pow_two] at he
  rwa [← he]

theorem signed_bound (R : Stack.Column U Q m) (X : CMatrix m) (hx : matrixOpNorm X ≤ 1)
    (δ ε : Fin n → Bool) :
    matrixOpNorm (finiteSignSum (fun i => finiteSignSum
      (Twins.block (liftJ R * X * (liftJ R)ᴴ) i) δ) ε) ≤ M := by
  rw [signed_action, matrixOpNorm]
  have he : ‖finiteSignSum R.J ε * X‖ ≤ ‖finiteSignSum R.J ε‖ :=
    (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_one _))
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  linarith only [signed_norm hm hu R δ, signed_norm hm hu R ε,
    sq_nonneg (‖finiteSignSum R.J δ‖ - ‖finiteSignSum R.J ε‖)]

theorem lifted_estimate [NeZero d] (R : Stack.Column U Q m)
    {T : CMatrix d →ₗ[ℂ] CMatrix d} {κ β : ℝ} (hc : FiniteUCPDefectControl U T κ β)
    (X : CMatrix m) (hx : matrixOpNorm X ≤ 1) :
    let B := liftJ R * X * (liftJ R)ᴴ
    let Z := amp n T B
    let u := liftAction n U
    rectHSNorm d (B - Z) ≤ (Real.sqrt κ)⁻¹ * Real.sqrt (matrixIntertwiningEnergy d u u B) +
      M * β ∧
    Real.sqrt (matrixIntertwiningEnergy d u u Z) ≤ M * β := by
  dsimp only
  rw [← Real.sqrt_sq (rectHSNorm_nonneg d _), norm_blocks, energy_blocks, energy_blocks]
  simp only [block_sub, block_amp]
  exact two_signs hc hm _ (signed_bound hm hu R X hx)

end MIPStar.Connes.Rim

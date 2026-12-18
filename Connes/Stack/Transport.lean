module

public import Connes.Stack.Energy
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §5. Transfer half-rank expansion through rectangular partial
isometries, with normalization fixed independently of the source and target.
This adapts the square-matrix calculations in GYZ, revision
714041680d5a7125d0f475d63241e433fce65713, ThomGame/Analysis/
MatrixALTIntertwiningDefect.lean and MatrixProjectionTransportDistance.lean. -/

namespace MIPStar.Connes.Stack

open ThomGame.Analysis Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m h : ℕ}

/-- Compress an arbitrary subprojection of the initial space. -/
theorem move_projection {J : Matrix (Fin d) (Fin m) ℂ} {p E : CMatrix m}
    (hJ : Jᴴ * J = E) (hE : IsStarProjection E) (hp : IsStarProjection p)
    (hle : p ≤ E) : IsStarProjection (J * p * Jᴴ) ∧
      J * p * Jᴴ ≤ J * Jᴴ ∧ (J * p * Jᴴ).rank = p.rank := by
  have hEp := (IsStarProjection.le_iff_mul_eq_right hp hE).mp hle
  have hy : IsStarProjection (J * p * Jᴴ) := by
    constructor
    · show (J * p * Jᴴ) * (J * p * Jᴴ) = J * p * Jᴴ
      calc
        _ = J * p * (Jᴴ * J) * p * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ, Matrix.mul_assoc (J * p), hEp,
          Matrix.mul_assoc J p p, hp.isIdempotentElem.eq]
    · show (J * p * Jᴴ)ᴴ = J * p * Jᴴ
      rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
        hp.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc]
  refine ⟨hy, ?_, ?_⟩
  · have hf : IsStarProjection (J * Jᴴ) := matrixPartialIsometry_final_projection
      (by rw [hJ]; exact hE)
    apply (IsStarProjection.le_iff_mul_eq_right hy hf).mpr
    calc
      _ = J * ((Jᴴ * J) * p) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, hEp]
  · have he : matrixTraceReal 1 (J * p * Jᴴ) = matrixTraceReal 1 p := by
      rw [matrixTraceReal_mul_comm 1 (J * p) Jᴴ, ← Matrix.mul_assoc, hJ, hEp]
    rw [matrixTraceReal_projection_rank 1 hy, matrixTraceReal_projection_rank 1 hp,
      Nat.cast_one, div_one, div_one] at he
    exact_mod_cast he

/-- The two supports have the same rank. -/
theorem support_ranks {J : Matrix (Fin d) (Fin m) ℂ} {E : CMatrix m} {Q : CMatrix d}
    (hJ : Jᴴ * J = E) (hJ' : J * Jᴴ = Q) (hE : IsStarProjection E)
    (hQ : IsStarProjection Q) : E.rank = Q.rank := by
  have he := matrixTraceReal_mul_comm 1 Jᴴ J
  rw [hJ, hJ', matrixTraceReal_projection_rank 1 hE, matrixTraceReal_projection_rank 1 hQ,
    Nat.cast_one, div_one, div_one] at he
  exact_mod_cast he

theorem left_partial_sq (r : ℕ) {J : Matrix (Fin d) (Fin m) ℂ}
    (hJ : IsStarProjection (Jᴴ * J)) {n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    rectHSNorm r (J * X)^2 ≤ rectHSNorm r X^2 := by
  have hf : Jᴴ * Jᴴᴴ ≤ 1 := by simpa only [conjTranspose_conjTranspose] using hJ.le_one
  have a := rectHSNorm_mul_sq_le_of_final_le_one r Xᴴ hf
  simpa only [← conjTranspose_mul, rectHSNorm_conjTranspose] using a

theorem right_partial_sq (r : ℕ) {J : Matrix (Fin d) (Fin m) ℂ}
    (hJ : IsStarProjection (Jᴴ * J)) {n : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) :
    rectHSNorm r (X * Jᴴ)^2 ≤ rectHSNorm r X^2 :=
  rectHSNorm_mul_sq_le_of_final_le_one r X
    (by rw [conjTranspose_conjTranspose]; exact hJ.le_one)

theorem right_projection_sq (r : ℕ) {p : CMatrix m} (hp : IsStarProjection p)
    (X : Matrix (Fin d) (Fin m) ℂ) : rectHSNorm r (X * p)^2 ≤ rectHSNorm r X^2 :=
  rectHSNorm_mul_sq_le_of_final_le_one r X
    (by rw [hp.isSelfAdjoint.isHermitian.eq, hp.isIdempotentElem.eq]; exact hp.le_one)

private theorem transfer_scalar {a b c x y n w : ℝ} (ha : a ≤ x) (hb : b ≤ y) (hd : c ≤ y)
    (hs : n ≤ 2 * a + 2 * w) (ht : w ≤ 2 * b + 2 * c) : n ≤ 2 * x + 8 * y := by
  linarith only [ha, hb, hd, hs, ht]

set_option maxHeartbeats 450000 in
/-- The generator inequality has a factor two on the original commutator
and accounts for both signed intertwining errors. -/
theorem generator_transfer (r : ℕ) (u : UnitaryMatrix d) (v : UnitaryMatrix m)
    {J : Matrix (Fin d) (Fin m) ℂ} {p : CMatrix m}
    (hJ : IsStarProjection (Jᴴ * J)) (hp : IsStarProjection p) :
    rectHSNorm r (u.val * (J * p * Jᴴ) - (J * p * Jᴴ) * u.val)^2 ≤
      2 * rectHSNorm r (v.val * p - p * v.val)^2 +
      8 * rectHSNorm r (u.val * J - J * v.val)^2 := by
  let A := J * (v.val * p - p * v.val) * Jᴴ
  let B := (u.val * J - J * v.val) * p * Jᴴ
  let D := ((u⁻¹).val * J - J * (v⁻¹).val) * p * Jᴴ
  have he : u.val * (J * p * Jᴴ) - (J * p * Jᴴ) * u.val = A + (B - Dᴴ) := by
    have hu : (u⁻¹).val = u.valᴴ := rfl
    have hv : (v⁻¹).val = v.valᴴ := rfl
    simp only [A, B, D, hu, hv, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_conjTranspose, hp.isSelfAdjoint.isHermitian.eq, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have ha : rectHSNorm r A ^ 2 ≤ rectHSNorm r (v.val * p - p * v.val)^2 :=
    (right_partial_sq r hJ _).trans (left_partial_sq r hJ _)
  have hb : rectHSNorm r B ^ 2 ≤ rectHSNorm r (u.val * J - J * v.val)^2 :=
    (right_partial_sq r hJ _).trans (right_projection_sq r hp _)
  have hd : rectHSNorm r Dᴴ ^ 2 ≤ rectHSNorm r (u.val * J - J * v.val)^2 := by
    rw [rectHSNorm_conjTranspose, ← inverse_norm r v u J]
    exact (right_partial_sq r hJ _).trans (right_projection_sq r hp _)
  rw [he]
  exact transfer_scalar ha hb hd (rectHSNorm_add_sq_le r A (B - Dᴴ))
    (rectHSNorm_sub_sq_le r B Dᴴ)

theorem energy_transfer (r : ℕ) (U : Fin h → UnitaryMatrix d) (v : Fin h → UnitaryMatrix m)
    {J : Matrix (Fin d) (Fin m) ℂ} {p : CMatrix m}
    (hJ : IsStarProjection (Jᴴ * J)) (hp : IsStarProjection p) :
    matrixIntertwiningEnergy r U U (J * p * Jᴴ) ≤
      2 * matrixIntertwiningEnergy r v v p + 8 * matrixIntertwiningEnergy r v U J := by
  have ht := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    fun j _ => generator_transfer r (U j) (v j) hJ hp) (lazyMarkovWeight_nonneg h)
  refine ht.trans_eq ?_
  simp only [matrixIntertwiningEnergy, sum_add_distrib, ← mul_sum]
  ring

#print axioms move_projection
#print axioms energy_transfer

end MIPStar.Connes.Stack

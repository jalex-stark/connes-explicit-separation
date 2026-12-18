module

public import Connes.Ease.Interface

@[expose] public section
/-! The scalar action on the omitted summand can be subtracted exactly.
This prevents the coverage loss from entering the energy bound. -/
namespace MIPStar.Connes.Ease

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m n h : ℕ} {Z : Matrix (Fin m) (Fin n) ℂ}
    {D : StarSubalgebra ℂ (CMatrix m)} {X : CMatrix n}

/-- Centering a contraction on the unused subspace leaves a matrix
supported exactly on the initial projection of the partial isometry.
If that projection is full one can take the scalar zero. -/
theorem center (hz : IsStarProjection (Zᴴ*Z)) {hd : Z*Zᴴ ∈ D}
    (hx : X ∈ Move.moved hd) (hn : matrixOpNorm X ≤ 1) :
    ∃ a : ℂ, ‖a‖ ≤ 1 ∧ (Zᴴ*Z)*(X-a • 1)*(Zᴴ*Z) = X-a • 1 := by
  by_cases h : Zᴴ*Z = 1
  · exact ⟨0,by norm_num,by simp only [h,Matrix.one_mul,Matrix.mul_one]⟩
  obtain ⟨Y,_,a,hX⟩ := hx
  have hi := matrixPartialIsometry_mul_initial hz
  have hf : (Zᴴ*Z) * Zᴴ = Zᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hi
  have hs : Z * (1 - Zᴴ*Z) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,hi,sub_self]
  have he : X * (1 - Zᴴ*Z) = a • (1 - Zᴴ*Z) := by
    rw [hX,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,hs,
      Matrix.mul_zero,zero_add]
  refine ⟨a,?_,?_⟩
  · have hp : 0 < matrixOpNorm (1 - Zᴴ*Z) := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    apply le_of_mul_le_mul_right _ hp
    rw [← matrixOpNorm_smul,← he]
    exact (matrixOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn hp.le)
  · rw [hX,add_sub_cancel_right, ← Matrix.mul_assoc (Zᴴ*Z) (Zᴴ*Y) Z,
      ← Matrix.mul_assoc (Zᴴ*Z) Zᴴ Y, hf, Matrix.mul_assoc (Zᴴ*Y) Z (Zᴴ*Z), hi]

/-- Subtracting scalars leaves commutators unchanged. Dividing by two
scales the square root of the energy by precisely one half. -/
theorem cost_half (U : Fin h → UnitaryMatrix n) (X : CMatrix n) (a : ℂ) :
    Crown.cost U X = 4 * Crown.cost U ((2 : ℂ)⁻¹ • (X - a • 1)) := by
  have hd (x : UnitaryMatrix n) :
      Crown.disp x ((2 : ℂ)⁻¹ • (X - a • 1)) = (2:ℝ)⁻¹ * Crown.disp x X := by
    rw [Crown.disp_eq,Crown.disp_eq,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.one_mul,sub_sub_sub_cancel_right,hsNorm_smul]
    norm_num
  simp only [Crown.cost,hd,mul_pow,← Finset.mul_sum]
  ring

/-- Every moved contraction reduces to a supported contraction with a
controlled energy ratio. No trace estimate is used in this reduction. -/
theorem supported (hz : IsStarProjection (Zᴴ*Z)) {hd : Z*Zᴴ ∈ D}
    (hx : X ∈ Move.moved hd) (hn : matrixOpNorm X ≤ 1)
    (U : Fin h → UnitaryMatrix n) :
    ∃ T ∈ Move.moved hd, matrixOpNorm T ≤ 1 ∧
      (Zᴴ*Z)*T*(Zᴴ*Z) = T ∧ Crown.cost U X = 4 * Crown.cost U T := by
  obtain ⟨a,ha,hc⟩ := center hz hx hn
  let A := Move.moved hd
  refine ⟨(2 : ℂ)⁻¹ • (X - a • 1),A.smul_mem
    (A.sub_mem hx (A.smul_mem A.one_mem a)) _,?_,?_,cost_half U X a⟩
  · have hb := (matrixOpNorm_add_le X (-(a • (1 : CMatrix n)))).trans
      (add_le_add hn (show matrixOpNorm (-(a • (1 : CMatrix n))) ≤ 1 from by
        rw [matrixOpNorm_neg,matrixOpNorm_smul]
        exact (mul_le_of_le_one_left (matrixOpNorm_nonneg _) ha).trans matrixOpNorm_one_le))
    rw [← sub_eq_add_neg] at hb
    rw [matrixOpNorm_smul,show ‖(2:ℂ)⁻¹‖ = (2:ℝ)⁻¹ by norm_num]
    linarith only [hb]
  · rw [Matrix.mul_smul,Matrix.smul_mul,hc]

#print axioms center
#print axioms supported

end
end MIPStar.Connes.Ease

module

public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §5. Intertwining energy is subadditive after taking square
roots, including products of rectangular contractions at any normalization. -/

namespace MIPStar.Connes.Twins

open ThomGame.Analysis Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] {h : ℕ}

theorem weighted_triangle (f g b : Fin h → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hle : ∀ i, f i ≤ g i + b i) :
    Real.sqrt (lazyMarkovWeight h * ∑ i, f i ^ 2) ≤
      Real.sqrt (lazyMarkovWeight h * ∑ i, g i ^ 2) +
        Real.sqrt (lazyMarkovWeight h * ∑ i, b i ^ 2) := by
  have hn := lazyMarkovWeight_nonneg h
  simp only [Real.sqrt_mul hn, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hg : 0 ≤ ∑ i, g i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (hf i) (hle i) 2).trans ?_
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, Real.sq_sqrt hg, Real.sq_sqrt hb]
  linarith only [Real.sum_mul_le_sqrt_mul_sqrt univ g b]

omit [DecidableEq ι] in
theorem contract_product {A : Matrix ι κ ℂ} {B : Matrix κ ν ℂ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (l2_opNorm_mul A B).trans ((mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem contract_adjoint {A : Matrix ι κ ℂ} (hA : ‖A‖ ≤ 1) : ‖Aᴴ‖ ≤ 1 := by
  rwa [l2_opNorm_conjTranspose]

theorem hs_right (r : ℕ) (A : Matrix ι κ ℂ) {B : Matrix κ ν ℂ}
    (hB : ‖B‖ ≤ 1) : rectHSNorm r (A * B) ≤ rectHSNorm r A := by
  letI : CStarAlgebra (Matrix κ κ ℂ) := {}
  have hh : B * Bᴴ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg (B * Bᴴ)
      (Matrix.posSemidef_self_mul_conjTranspose B).nonneg).mp
        (contract_product hB (contract_adjoint hB))
  exact (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
    (rectHSNorm_mul_sq_le_of_final_le_one r A hh)

theorem hs_left (r : ℕ) {A : Matrix ι κ ℂ} (hA : ‖A‖ ≤ 1) (B : Matrix κ ν ℂ) :
    rectHSNorm r (A * B) ≤ rectHSNorm r B := by
  have he := hs_right r Bᴴ (contract_adjoint hA)
  simpa only [← conjTranspose_mul, rectHSNorm_conjTranspose] using he

theorem energy_product (r : ℕ) (U : Fin h → unitaryGroup ν ℂ)
    (V : Fin h → unitaryGroup ι ℂ) (u : Fin h → unitaryGroup κ ℂ)
    {A : Matrix ι κ ℂ} {B : Matrix κ ν ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy r U V (A * B)) ≤
      Real.sqrt (matrixIntertwiningEnergy r u V A) +
        Real.sqrt (matrixIntertwiningEnergy r U u B) := by
  unfold matrixIntertwiningEnergy
  apply weighted_triangle _ _ _ (fun _ => rectHSNorm_nonneg _ _)
  intro j
  have he : (V j).val * (A * B) - (A * B) * (U j).val =
      ((V j).val * A - A * (u j).val) * B + A * ((u j).val * B - B * (U j).val) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, sub_add_sub_cancel]
  rw [he]
  exact (rectHSNorm_add_le r _ _).trans (add_le_add (hs_right r _ hB) (hs_left r hA _))

theorem energy_adjoint (r : ℕ) (U : Fin h → unitaryGroup κ ℂ)
    (V : Fin h → unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) :
    matrixIntertwiningEnergy r V U Aᴴ = matrixIntertwiningEnergy r U V A := by
  unfold matrixIntertwiningEnergy
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hu : (U j).val * ((U j)⁻¹).val = 1 := (U j).prop.2
  have hv : ((V j)⁻¹).val * (V j).val = 1 := (V j).prop.1
  have he : ((V j)⁻¹).val * A - A * ((U j)⁻¹).val =
      ((V j)⁻¹).val * (A * (U j).val - (V j).val * A) * ((U j)⁻¹).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc ((V j)⁻¹).val (V j).val, hv,
      Matrix.one_mul, Matrix.mul_assoc ((V j)⁻¹).val, Matrix.mul_assoc A, hu, Matrix.mul_one]
  rw [← rectHSNorm_conjTranspose, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, rectHSNorm_sub_comm]
  change rectHSNorm r (((V j)⁻¹).val * A - A * ((U j)⁻¹).val)^2 = _
  rw [he, rectHSNorm_two_unitaries, rectHSNorm_sub_comm]

theorem energy_sandwich (r : ℕ) (U : Fin h → unitaryGroup κ ℂ)
    (V : Fin h → unitaryGroup ι ℂ) {A : Matrix ι κ ℂ} {X : Matrix κ κ ℂ}
    (hA : ‖A‖ ≤ 1) (hX : ‖X‖ ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy r V V (A * X * Aᴴ)) ≤
      Real.sqrt (matrixIntertwiningEnergy r U U X) +
        2 * Real.sqrt (matrixIntertwiningEnergy r U V A) := by
  have ht := energy_product r V V U (contract_product hA hX) (contract_adjoint hA)
  rw [energy_adjoint] at ht
  linarith only [ht, energy_product r U V U hA hX]

#print axioms weighted_triangle
#print axioms energy_product
#print axioms energy_sandwich

end MIPStar.Connes.Twins

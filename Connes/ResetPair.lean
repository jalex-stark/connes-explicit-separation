module

public import Connes.ResetSpin

@[expose] public section
/-! RESET §6. Two near-scalar unitaries for a contraction H detect
at least half the squared commutator. -/
namespace MIPStar.Connes.Reset

open Matrix Finset ThomGame.Analysis
open scoped MatrixIndexCompat
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {m : ℕ} {E H X : CMatrix m}

theorem cost_at_scalar {U : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    hsNorm (br U X)^2 ≤ 4 * hsNorm (U-Complex.I • (1:CMatrix m))^2 := by
  let Y := U-Complex.I • (1:CMatrix m)
  have eq : br U X = br Y X := by
    simp only [Y,br,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,sub_sub_sub_cancel_right]
  have f : hsNorm (br Y X) ≤ 2*hsNorm Y := by
    apply (rectHSNorm_sub_le m (Y*X) (X*Y)).trans
    have a := (hsNorm_mul_le_right Y X).trans (mul_le_mul_of_nonneg_left hx (hsNorm_nonneg _))
    have b := (hsNorm_mul_le_left X Y).trans (mul_le_mul_of_nonneg_right hx (hsNorm_nonneg _))
    simpa only [mul_one,one_mul,two_mul] using add_le_add a b
  rw [eq]
  apply (pow_le_pow_left₀ (hsNorm_nonneg _) f 2).trans
  rw [mul_pow]
  norm_num [Y]

def pairOf (H : CMatrix m) (h : matrixOpNorm H ≤ 1) (b : Bool) : UnitaryMatrix m :=
  if b then spin (realPart H) ((realPart.norm_le H).trans h)
  else spin (imaginaryPart H) ((imaginaryPart.norm_le H).trans h)

variable (h : matrixOpNorm H ≤ 1)

theorem pair_comm (p : IsStarProjection E) (g : Commute E H) (b : Bool) :
    Commute E (pairOf H h b).val := by
  have s : Commute E (star H) := by
    show E * star H = star H * E
    simpa only [StarMul.star_mul,p.isSelfAdjoint.star_eq] using congrArg star g.eq.symm
  cases b
  · apply spin_comm (imaginaryPart H) ((imaginaryPart.norm_le H).trans h)
    rw [imaginaryPart_apply_coe]
    exact ((g.sub_right s).smul_right _).smul_right _
  · apply spin_comm (realPart H) ((realPart.norm_le H).trans h)
    rw [realPart_apply_coe]
    exact (g.add_right s).smul_right _

theorem divide (H : CMatrix m) (X : CMatrix m) :
    hsNorm (br H X)^2 ≤ 2 * hsNorm (br (realPart H) X)^2 +
      2 * hsNorm (br (imaginaryPart H) X)^2 := by
  have e : br H X = br (realPart H) X + Complex.I • br (imaginaryPart H) X := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart H]
    simp only [br,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
    abel
  rw [e]
  apply (rectHSNorm_add_sq_le m _ _).trans
  simp only [rectHSNorm_smul,Complex.norm_I,one_mul]
  exact le_rfl

theorem pair_lower (X : CMatrix m) :
    hsNorm (br H X)^2 ≤ 2 * ∑ b, hsNorm (br (pairOf H h b).val X)^2 := by
  rw [Fintype.sum_bool,mul_add]
  apply (divide H X).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hsNorm_nonneg _)
        (spin_lower (realPart H) ((realPart.norm_le H).trans h) X) 2) (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hsNorm_nonneg _)
        (spin_lower (imaginaryPart H) ((imaginaryPart.norm_le H).trans h) X) 2) (by norm_num)

theorem pair_cost [NeZero m] (hx : matrixOpNorm X ≤ 1) :
    (∑ b, hsNorm (br (pairOf H h b).val X)^2) ≤ 8 * hsNorm H^2 := by
  have g (A : selfAdjoint (CMatrix m)) (p : ‖A‖ ≤ 1) :
      hsNorm (br (spin A p).val X)^2 ≤ 8 * hsNorm A.val^2 :=
    (cost_at_scalar hx).trans ((mul_le_mul_of_nonneg_left (spin_dist A p)
      (by norm_num : (0:ℝ) ≤ 4)).trans (by linarith))
  have e := hsNorm_selfAdjoint_add_I_smul_sq (realPart H).property (imaginaryPart H).property
  rw [realPart_add_I_smul_imaginaryPart] at e
  rw [Fintype.sum_bool,e,mul_add]
  exact add_le_add (g (realPart H) ((realPart.norm_le H).trans h))
    (g (imaginaryPart H) ((imaginaryPart.norm_le H).trans h))

#print axioms pair_lower
#print axioms pair_cost
end
end MIPStar.Connes.Reset

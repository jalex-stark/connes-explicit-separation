module

public import Connes.Move.Gram

@[expose] public section
/-! Energy bookkeeping for FINITE2.md §7. The elementary squared estimates cost
a factor two on the input energy root, within the 2048 coefficient of Regular. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d m n h : ℕ}

theorem energy_adj (r : ℕ) (U : Fin h → UnitaryMatrix d) (V : Fin h → UnitaryMatrix m)
    (Z : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r V U Zᴴ = matrixIntertwiningEnergy r U V Z := by
  unfold matrixIntertwiningEnergy
  congr 1
  apply sum_congr rfl
  intro i _
  have he : (U i).val * Zᴴ - Zᴴ * (V i).val =
      (U i).val * ((V i).val * Z - Z * (U i).val)ᴴ * (V i).val := by
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,
      ← Matrix.mul_assoc _ (U i).valᴴ,show (U i).val*(U i).valᴴ = 1 from (U i).prop.2,
      Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,show (V i).valᴴ*(V i).val = 1
        from (V i).prop.1,Matrix.mul_one]
  rw [he,rectHSNorm_mul_unitary,rectHSNorm_unitary_mul,rectHSNorm_conjTranspose]

theorem energy_mul (r : ℕ) (U : Fin h → UnitaryMatrix d) (V : Fin h → UnitaryMatrix m)
    (W : Fin h → UnitaryMatrix n) {X : Matrix (Fin n) (Fin m) ℂ}
    {Y : Matrix (Fin m) (Fin d) ℂ} (hx : Small X) (hy : Small Y) :
    matrixIntertwiningEnergy r U W (X*Y) ≤ 2 * matrixIntertwiningEnergy r V W X +
      2 * matrixIntertwiningEnergy r U V Y := by
  have h0 (i) : rectHSNorm r ((W i).val * (X*Y) - X*Y*(U i).val)^2 ≤
      2 * rectHSNorm r ((W i).val * X - X * (V i).val)^2 +
      2 * rectHSNorm r ((V i).val * Y - Y * (U i).val)^2 := by
    have he : (W i).val * (X*Y) - X*Y*(U i).val =
        ((W i).val * X - X * (V i).val) * Y + X * ((V i).val * Y - Y * (U i).val) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [he]
    refine (rectHSNorm_add_sq_le r _ _).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (hy.right r) _) (by norm_num)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (hx.left r) _) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => h0 i))
    (lazyMarkovWeight_nonneg h)
  simpa only [matrixIntertwiningEnergy,sum_add_distrib,← Finset.mul_sum,mul_add,
    mul_left_comm (lazyMarkovWeight h) 2] using h1

theorem energy_range (r : ℕ) (U : Fin h → UnitaryMatrix d) (V : Fin h → UnitaryMatrix m)
    {Z : Matrix (Fin m) (Fin d) ℂ} (hz : Small Z) :
    matrixIntertwiningEnergy r V V (Z*Zᴴ) ≤ 4 * matrixIntertwiningEnergy r U V Z := by
  have h := energy_mul r V U V hz hz.adj
  rw [energy_adj] at h
  linarith only [h]

theorem energy_push (r : ℕ) (U : Fin h → UnitaryMatrix d) (V : Fin h → UnitaryMatrix m)
    {Z : Matrix (Fin m) (Fin d) ℂ} (hz : Small Z) {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    matrixIntertwiningEnergy r V V (Z * X * Zᴴ) ≤
      4 * matrixIntertwiningEnergy r U U X + 6 * matrixIntertwiningEnergy r U V Z := by
  have h₁ := energy_mul r U U V hz (small_op hx)
  have h₂ := energy_mul r V U V (hz.mul (small_op hx)) hz.adj
  rw [energy_adj] at h₂
  linarith only [h₁,h₂]

theorem energy_cost (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    matrixIntertwiningEnergy d U U X = Crown.cost U X := by
  simp only [Crown.cost,Crown.disp_eq,matrixIntertwiningEnergy,rectHSNorm_eq_hsNorm]

theorem energy_double (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    matrixIntertwiningEnergy d (Fin.append U U) (Fin.append U U) X = Crown.cost U X := by
  have hw : lazyMarkovWeight (h+h) = (1/2 : ℝ) * lazyMarkovWeight h := by
    rw [lazyMarkovWeight,lazyMarkovWeight,Nat.cast_add,← two_mul]
    rw [mul_left_comm, _root_.mul_inv_rev, one_div,mul_comm]
  simp only [← energy_cost,matrixIntertwiningEnergy,Fin.sum_univ_add,Fin.append_left,
    Fin.append_right,hw]
  ring

#print axioms energy_range
#print axioms energy_push
#print axioms energy_double

end
end MIPStar.Connes.Move

import scratch.connes.Accel.Mass
import scratch.connes.Accel.SumPath

/-! The normalized error along one complete heat path. Keeping the
sum of squared errors saves ten places in the tolerance. -/
namespace MIPStar.Connes.Accel
open AltPort Crown Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d r m n : ℕ} {B : Base d} {X : CMatrix d} {e a : ℝ}

theorem tested_shears (h : Tested B X e)
    (he : 0 ≤ e) (hx : IsSelfAdjoint X) : Gap B.shears (512*e) X := by
  have u := shear_mixed B.shears hx he h.shear
  have hy := sq_nonneg (Real.sqrt (matrixCoordinateEnergy B.shears X)/16 - 512*e)
  have hn := matrixCoordinateEnergy_nonneg B.shears X
  rw [sub_sq,div_pow,Real.sq_sqrt hn] at hy
  rw [Gap,cost_egy]
  linarith only [u,hy,hn,mul_nonneg he (Real.sqrt_nonneg (matrixCoordinateEnergy B.shears X))]

variable [NeZero d]
theorem tested_powers (h : Tested B X e) (hx : IsSelfAdjoint X) :
    Gap B.powers (512*e) X := by
  have t := FiveSharp.pointwise B X (h.shift_bound hx)
  rw [Gap,cost_egy]
  linarith only [t,sq_nonneg e]

theorem total_path [NeZero r] (hn : n = 2^21) (hm : m ≤ 2000)
    (B : Base d) (U : Fin r → UnitaryMatrix d) (X : CMatrix d)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (h : ∀ {Y e}, Tested B Y e → 0 ≤ e → IsSelfAdjoint Y → Gap U (512*e) Y)
    (hf : ∑ i : Fin (n+1), total B (heat U i.val X) ≤ (budget (m+60) a)^2) :
    Estimate U n (budget (m+61) a) X := by
  let f (i : ℕ) := 512 * Real.sqrt (total B (heat U i X))
  have p (i : ℕ) := (sound_heat U i).pos hp
  have l : Fees U X n f := by
    intro i _
    refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),?_⟩
    exact h (total_tested B (p i) ((sound_heat U i).le_one hu))
      (Real.sqrt_nonneg _) (p i).isSelfAdjoint
  apply l.estimate hn (budget_nonneg _ ha)
  · have h0 : cost U X ≤ (2*a)^2 := by
      rw [cost_egy]
      exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
        (pow_le_pow_left₀ (hsNorm_nonneg _) hx 2)
    apply (mul_le_mul_of_nonneg_left h0 (tiny_pos _).le).trans
    rw [budget_sq,show tiny 5420 * (2*a)^2 = 2^2 * budget 5420 (a^2) by rw [budget]; ring]
    exact budget_shift (sq_nonneg _) (by omega)
  · rw [Fin.sum_univ_eq_sum_range (fun i => total B (heat U i X)),sum_range_succ] at hf
    have ht : (∑ i ∈ range n, total B (heat U i X)) ≤ (budget (m+60) a)^2 :=
      (le_add_of_nonneg_right (total_pos B (p n))).trans hf
    have eq (i : ℕ) : (f i)^2 = 512^2 * total B (heat U i X) := by
      unfold f
      rw [mul_pow,Real.sq_sqrt (total_pos B (p i))]
    simp only [eq,← mul_sum]
    apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    rw [← budget_double (m+60)]
    exact le_of_eq (by ring)

#print axioms total_path
end MIPStar.Connes.Accel

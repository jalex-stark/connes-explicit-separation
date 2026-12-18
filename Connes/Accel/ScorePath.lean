module

public import Connes.Accel.Ledger
public import Connes.Accel.SumPath

@[expose] public section
/-! The normalized error along one complete heat path. Keeping the
sum of squared errors saves ten places in the tolerance. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d r m n : ℕ} {B : Base d} {X : CMatrix d} {e a : ℝ}

variable [NeZero d]
theorem score_path [NeZero r] (hn : n = 2^21) (hm : m ≤ 2000)
    (B : Base d) (U : Fin r → UnitaryMatrix d) (X : CMatrix d)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (h : ∀ {Y}, 0 ≤ Y → Y ≤ 1 → Gap U (512*Real.sqrt (score B Y)) Y)
    (hf : ∑ i : Fin (n+1), scoreAt B (heat U i.val X) ≤ (budget (m+60) a)^2) :
    Estimate U n (budget (m+61) a) X := by
  let f (i : ℕ) := 512 * Real.sqrt (scoreAt B (heat U i X))
  have p (i : ℕ) := (sound_heat U i).pos hp
  have hs (i : ℕ) : 0 ≤ scoreAt B (heat U i X) := score_pos B (p i)
  have l : Fees U X n f := by
    intro i _
    refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),?_⟩
    exact h (p i) ((sound_heat U i).le_one hu)
  apply l.estimate hn (budget_nonneg _ ha)
  · have h0 : cost U X ≤ (2*a)^2 := by
      rw [cost_egy]
      exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
        (pow_le_pow_left₀ (hsNorm_nonneg _) hx 2)
    apply (mul_le_mul_of_nonneg_left h0 (tiny_pos _).le).trans
    rw [budget_sq,show tiny 5420 * (2*a)^2 = 2^2 * budget 5420 (a^2) by rw [budget]; ring]
    exact budget_shift (sq_nonneg _) (by omega)
  · rw [Fin.sum_univ_eq_sum_range (fun i => scoreAt B (heat U i X)),sum_range_succ] at hf
    have ht : (∑ i ∈ range n, scoreAt B (heat U i X)) ≤ (budget (m+60) a)^2 :=
      (le_add_of_nonneg_right (hs n)).trans hf
    have eq (i : ℕ) : (f i)^2 = 512^2 * scoreAt B (heat U i X) := by
      unfold f
      rw [mul_pow,Real.sq_sqrt (hs i)]
    simp only [eq,← mul_sum]
    apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    rw [← budget_double (m+60)]
    exact le_of_eq (by ring)

#print axioms score_path
end MIPStar.Connes.Accel

module

public import Connes.Accel.Iterate

@[expose] public section
/-! Direct control of heat paths on operator-norm contractions. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
variable {d h r n : ℕ} {U : Fin h → UnitaryMatrix d} {q : ℝ}

def Global (U : Fin h → UnitaryMatrix d) (q : ℝ) :=
  ∀ X, matrixOpNorm X ≤ 1 → Gap U q X

theorem Global.of_weak {l e : ℝ} (h : FiniteMatrixWeakGap U l e) (hl : 1/200 ≤ l)
    (he : e ≤ q^2) : Global U q := by
  intro X hx
  rw [Gap,cost_egy]
  linarith only [h X hx,he,mul_le_mul_of_nonneg_right hl (matrixCoordinateEnergy_nonneg U X)]

variable [NeZero d] [NeZero h]

theorem Global.estimate (g : Global U (tiny (r+55))) (hr : r ≤ 3800) (hn : n = 2^21)
    {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) : Estimate U n (tiny (r+55)) X := by
  have p : Path U n (tiny (r+55)) X := fun i _ => g _ (heat_op U i hx)
  apply p.estimate hn (tiny_pos _).le
  have m : cost U X ≤ 1 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      ((pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_le_matrixOpNorm X).trans hx) 2).trans_eq
        (one_pow _))
  rw [tiny_pow]
  exact (mul_le_of_le_one_right (tiny_pos _).le m).trans (tiny_anti (by omega))

theorem Global.first (g : Global U (tiny (r+55))) (hr : r ≤ 3800)
    {L : Fin 5 → UnitaryMatrix d}
    (hc : ∀ X, cost U X ≤ 6 * ∑ i, disp (L i) X ^ 2)
    (k : ∀ X i, disp (L i) X ^ 2 ≤ 380 * cost U X) :
    Ready L (tiny r) := by
  refine ⟨matrixMarkovPowerCP U (2^21),matrixLazyMarkov_pow_one U _,
    matrixLazyMarkov_pow_trace U _,(tiny_pos _).le,?_,?_⟩
  · intro X hx
    rw [inverse_root,← cost_egy]
    have a := hc X
    rw [cost_sum] at a
    norm_num at a
    have p : Real.sqrt (cost U X) ≤ 12*Real.sqrt (cost L X) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by
        linarith only [a,cost_pos L X, Real.sq_sqrt (cost_pos L X)]⟩
    have z := (g.estimate hr rfl hx).dist
    rw [Nat.cast_pow,Nat.cast_ofNat] at z
    exact z.trans (add_le_add
      (by linarith only [p,Real.sqrt_nonneg (cost L X)]) (tiny_mul (by omega)))
  · intro X hx
    rw [← cost_egy]
    have u := (g.estimate hr rfl hx).root
    have a (i : Fin 5) : disp (L i) (heat U (2^21) X) ≤ 320*tiny (r+55) := by
      apply (sq_le_sq₀ (disp_pos _ _) (mul_nonneg (by norm_num) (tiny_pos _).le)).mp
      linarith only [k (heat U (2^21) X) i,cost_upper u,sq_nonneg (tiny (r+55))]
    have b : 2^8 * tiny (r+55) ≤ tiny r := tiny_mul (by omega)
    exact (cost_sup L _ a).trans (by linarith only [b,tiny_pos (r+55)])

#print axioms Global.estimate
#print axioms Global.first
end MIPStar.Connes.Accel

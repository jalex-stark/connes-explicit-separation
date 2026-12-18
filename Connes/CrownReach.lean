module

public import Connes.CrownIterate
public import Connes.CrownRelative
public import Connes.CrownRapid

@[expose] public section
/-! Relative smoothing. The numerical error at 1024 repetitions is
small enough for the existing finite reconstruction theorem. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h : ℕ} [NeZero d] [NeZero h]

theorem inverse_root : (Real.sqrt ((1/2 : ℝ)^20))⁻¹ = 1024 := by
  rw [show (1/2 : ℝ)^20 = (1/1024)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The repeated CP map supplies both estimates of finite reconstruction. -/
theorem Improvement.ready {U : Fin h → UnitaryMatrix d}
    {Φ : CMatrix d →CP CMatrix d} (p : Improvement U Φ (tiny 4660)) :
    Ready U (tiny 4550) := by
  refine ⟨chain Φ 1024,p.unit _,p.preserves _,(tiny_pos _).le,?_,?_⟩
  · intro X hx
    rw [inverse_root,← cost_egy]
    have q : ((1024:ℕ):ℝ) * (2^97*tiny 4660) ≤ tiny 4550 := by
      rw [← mul_assoc,show ((1024:ℕ):ℝ)*2^97 = 2^107 by norm_num]
      exact tiny_mul (by decide)
    exact ((le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans
        (p.distance 1024 X hx)).trans (add_le_add le_rfl q)
  · intro X hx
    rw [← cost_egy]
    have z : Real.sqrt (cost U X) ≤ 1 := by
      rw [cost_egy]
      exact (matrixCoordinateEnergy_sqrt_le_hsNorm U X).trans
        ((hsNorm_le_matrixOpNorm X).trans hx)
    have k : tiny (8*1024) * Real.sqrt (cost U X) ≤ tiny 4551 :=
      (mul_le_of_le_one_right (tiny_pos _).le z).trans (tiny_anti (by decide))
    exact (p.decay 1024 X hx).trans
      ((add_le_add k (tiny_mul (by decide))).trans_eq (tiny_two 4550))

/-- The five-letter channel reaches the same accuracy in one power. -/
theorem positive_ready {L : Fin 5 → UnitaryMatrix d} {U : Fin h → UnitaryMatrix d}
    (hc : ∀ X, cost U X ≤ 6 * ∑ i, disp (L i) X ^ 2)
    (k : ∀ X i, disp (L i) X ^ 2 ≤ 380 * cost U X)
    (g : Good U (2^26) (tiny 4660)) : Ready L (tiny 4550) := by
  refine ⟨matrixMarkovPowerCP U (2^26),matrixLazyMarkov_pow_one U _,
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
    exact (g X hx).1.trans (by
      linarith only [p,Real.sqrt_nonneg (cost L X),
        tiny_anti (show 4550 ≤ 4660 by decide)])
  · intro X hx
    rw [← cost_egy]
    have a := cost_sup L _ (initial_bound k (show AtHeat U (2^26) (tiny 4660) X from g X hx))
    have b : 2^4 * tiny 4660 ≤ tiny 4550 := tiny_mul (by decide)
    exact a.trans (by linarith only [b,tiny_pos 4660])

#print axioms positive_ready
#print axioms Improvement.ready

end
end MIPStar.Connes.Crown

module

public import Connes.CrownClosest

@[expose] public section
/-! Relative smoothing. Explicit constants for one block are kept
apart from the operator calculation. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
noncomputable section

/-- Unsquared estimate for one generator after one whole block. -/
theorem relative_numbers {a p u w r s e : ℝ} {n : ℕ}
    (hn : n ≤ 2^26) (hs : 0 ≤ s) (he : 0 ≤ e)
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (P : p ≤ 9*s) (U : u ≤ 2048*e + 4*s)
    (W : w ≤ (2^15*(e+s))^2) (R : r ≤ (2^12*s)^2)
    (h : a^2 ≤ p^2 + 2*p*u + n*(w/2^90+2^90*r)) :
    a ≤ e/256 + 2^86*s := by
  have k : (n : ℝ) ≤ 2^26 := by exact_mod_cast hn
  have l := pow_le_pow_left₀ hp P 2
  have m := mul_le_mul P U hu (by positivity)
  have q := mul_le_mul k
    (add_le_add (div_le_div_of_nonneg_right W (by positivity : (0:ℝ) ≤ 2^90))
      (mul_le_mul_of_nonneg_left R (by positivity : (0:ℝ) ≤ 2^90)))
    (by positivity) (by positivity)
  apply le_of_not_gt
  intro bad
  have z := pow_lt_pow_left₀ bad (by positivity : 0 ≤ e/256 + 2^86*s)
    (by decide : 2 ≠ (0:ℕ))
  linarith only [h,l,m,q,z,sq_nonneg s,sq_nonneg e,mul_nonneg hs he]

variable {d h : ℕ}

/-- The single-input heat estimates, without a uniformity assumption. -/
def AtHeat (U : Fin h → UnitaryMatrix d) (n : ℕ) (s : ℝ) (X : CMatrix d) :=
  hsNorm (X - heat U n X) ≤ 46*Real.sqrt (cost U X)+s ∧
  Real.sqrt (cost U (heat U n X)) ≤ s

theorem disp_le_sqrt [NeZero h] (U : Fin h → UnitaryMatrix d) (X : CMatrix d)
    (i : Fin h) {k : ℝ} (hk : 0 ≤ k) (hc : 4*(h : ℝ) ≤ k^2) :
    disp (U i) X ≤ k * Real.sqrt (cost U X) := by
  apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (cost_pos _ _)]
  exact (cost_single U X i).trans (mul_le_mul_of_nonneg_right hc (cost_pos _ _))

#print axioms relative_numbers

end
end MIPStar.Connes.Crown

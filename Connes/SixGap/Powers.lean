module

public import Connes.SixGap.Pairs
public import Connes.FiveSharp.Five
public import Connes.CrownWeak

@[expose] public section
/-!
# Lazy Markov gap for the full list of 95 powers

The reindexing is the one in CrownEnergy, applied to the literal entries
of Weighted.Six. The two estimates on the Heisenberg array and the full
five-term summation are those already established in FiveSharp.
-/

namespace MIPStar.Connes.SixGap

open Crown Crown.Grid ThomGame.Analysis Weighted FiveSharp Finset

noncomputable section

variable {d : ℕ} {δ : ℝ} {B : Six d}

/-- Reindex a sum over the 95-tuple. -/
theorem sum_pow {E : Type*} [AddCommMonoid E] (B : Six d)
    (f : UnitaryMatrix d → E) :
    ∑ i, f (B.powers i) = ∑ i, ∑ n : F, f (B.H i ^ n.val) := by
  rw [← Equiv.sum_comp Base.index (fun i => f (B.powers i)), Fintype.sum_prod_type]
  simp only [Six.powers, Equiv.symm_apply_apply]

theorem markov_powers (B : Six d) (X : CMatrix d) :
    ∑ i, loss (B.H i) X = (10 : ℝ) • (X - matrixLazyMarkov B.powers X) := by
  have m := sum_pow B (fun u => act u X + act u⁻¹ X)
  rw [matrixLazyMarkov_apply]
  unfold act at m
  rw [m, Complex.coe_smul, Complex.coe_smul, lazyMarkovWeight]
  simp only [loss, cyclic, avg, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, Nat.cast_ofNat, sum_add_distrib, ← smul_sum]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  norm_num
  module

variable [NeZero d]

/-- A single matrix only needs the two section comparisons on that matrix. -/
theorem pointwise (B : Six d) (X : CMatrix d) {e : ℝ}
    (h : ∀ i j, Shift e (B.H i) (B.H j) X) :
    1 / 200 * matrixCoordinateEnergy B.powers X ≤
      hsNorm (X - matrixLazyMarkov B.powers X) ^ 2 + (524288 / 100) * e ^ 2 := by
  have u := FiveSharp.five (metric d) X (fun i => loss (B.H i) X) e
    (fun i j => pair_bound (h i j)) (fun i => diagonal_bound (h i i))
  rw [metric_self, markov_powers, (metric d).scale', hs_scale, cost_dot, cost_egy,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at u
  linarith only [u]

/-- Direct gap with the improved 14δ bound on local relations. -/
theorem weak_core (g : B.Strong δ) :
    FiniteMatrixWeakGap B.powers (1/200) (2^51 * δ^2) := by
  intro X hx
  have h := pointwise B X (fun i j => shift_of_local (local19 g i j) hx)
  linarith only [h, sq_nonneg δ]

/-- The dyadic weak gap used to heat the nine-generator compressor tuple. -/
theorem weak (g : B.Strong δ) :
    FiniteMatrixWeakGap B.powers (1/256) ((2^32*δ)^2) := by
  intro X hx
  have h := weak_core g X hx
  rw [← cost_egy] at h ⊢
  linarith only [h, cost_pos B.powers X, sq_nonneg δ]

end
end MIPStar.Connes.SixGap

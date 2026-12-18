module

public import Connes.CrownHeat
public import Connes.Weighted.Dyadic

@[expose] public section
/-! Pointwise weak gaps along a single heat path. The recurrence uses
the initial tracial norm, so the result still applies to very small
corners. See also RootSOS.HeatEstimate and Gao–Yu–Zhi,
ThomGame/Analysis/FiniteUCPWeakGapHeat.lean at
714041680d5a7125d0f475d63241e433fce65713, via ThomGame.Analysis. -/

namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown RootSOS

noncomputable section

variable {d h : ℕ} [NeZero d] [NeZero h] {a ε : ℝ}

/-- A test at a single matrix, independent of its operator norm. -/
def AtGap (U : Fin h → UnitaryMatrix d) (X : CMatrix d) (ε : ℝ) : Prop :=
  matrixCoordinateEnergy U X / 512 ≤ hsNorm (X - matrixLazyMarkov U X)^2 + ε

theorem heat_path (U : Fin h → UnitaryMatrix d) (X : CMatrix d)
    (hε : 0 ≤ ε) (n : ℕ) (hp : ∀ i < n, AtGap U (heat U i X) ε) :
    matrixCoordinateEnergy U (heat U n X) ≤
      (1 - (1/512 : ℝ))^n * matrixCoordinateEnergy U X + 512 * ε ∧
    hsNorm (X - heat U n X) ≤
      46 * (Real.sqrt (matrixCoordinateEnergy U X) -
        Real.sqrt (matrixCoordinateEnergy U (heat U n X))) + n * Real.sqrt ε := by
  induction n with
  | zero =>
    simp only [heat, pow_zero, Module.End.one_apply, one_mul, sub_self, hsNorm_zero,
      mul_zero, Nat.cast_zero, zero_mul, add_zero, le_refl, and_true]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    let Y := heat U n X
    have hgap := hp n (lt_add_one n)
    change AtGap U Y ε at hgap
    obtain ⟨he, hd⟩ := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    have drop := finiteUCP_matrix_energy_drop U Y
    have step := heat_scalar (matrixCoordinateEnergy_nonneg U _) (hsNorm_nonneg _)
      hε drop hgap
    have hm : heat U (n+1) X = matrixLazyMarkov U Y := by
      rw [heat, pow_succ', Module.End.mul_apply]
    rw [hm]
    constructor
    · change matrixCoordinateEnergy U Y ≤ _ at he
      unfold AtGap at hgap
      rw [pow_succ]
      linarith only [he, drop, hgap]
    · have ht := triangle X Y (matrixLazyMarkov U Y)
      rw [Nat.cast_succ]
      exact (ht.trans (add_le_add hd step)).trans_eq (by dsimp only [Y]; ring)

omit [NeZero d] [NeZero h] in
theorem heat_decay :
    (1 - (1/512 : ℝ))^(2^26 : ℕ) ≤ tiny 10840 := by
  have hb : (1 : ℝ) - 1/512 ≤ Real.exp (-(1/512 : ℝ)) := by
    linarith only [Real.add_one_le_exp (-(1/512 : ℝ))]
  refine (pow_le_pow_left₀ (by norm_num) hb _).trans ?_
  rw [← Real.exp_nat_mul]
  apply le_trans _ (exp_tiny 10840)
  rw [Real.exp_le_exp]
  norm_num

/-- A relative budget on a long path, with all errors proportional to a. -/
theorem path_budget (U : Fin h → UnitaryMatrix d) (X : CMatrix d)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a)
    (hp : ∀ i < 2^26, AtGap U (heat U i X) ((budget 5440 a)^2)) :
    hsNorm (X - heat U (2^26) X) ≤ 46 * Real.sqrt (cost U X) + budget 5410 a ∧
    Real.sqrt (cost U (heat U (2^26) X)) ≤ budget 5410 a := by
  obtain ⟨he, hd⟩ := heat_path U X (sq_nonneg _) _ hp
  rw [cost_egy, cost_egy]
  constructor
  · refine hd.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) (by norm_num)
    · rw [Real.sqrt_sq (budget_nonneg _ ha), Nat.cast_pow, Nat.cast_ofNat]
      exact budget_shift ha (by decide)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨budget_nonneg _ ha, he.trans ?_⟩
    have ha2 := sq_nonneg a
    have h0 := (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      (pow_le_pow_left₀ (hsNorm_nonneg X) hx 2)
    have h1 := mul_le_mul heat_decay h0 (matrixCoordinateEnergy_nonneg U X)
      (tiny_pos _).le
    rw [budget_sq, budget_sq]
    apply le_trans (add_le_add h1 le_rfl)
    have hc : tiny 10840 * (2*a)^2 = 2^2 * budget 10840 (a^2) := by
      rw [budget]; ring
    rw [hc]
    exact (add_le_add (budget_shift (k := 10821) ha2 (by decide))
      (budget_scale (k := 10821) (m := 9) ha2 (by norm_num) (by decide))).trans_eq
      (budget_double 10820 _)

#print axioms heat_path
#print axioms path_budget

end
end MIPStar.Connes.Weighted

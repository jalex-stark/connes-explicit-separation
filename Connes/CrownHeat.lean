module

public import Connes.CrownTwirlBound
public import Connes.RootSOS.Heat

@[expose] public section
/-! FINITE2 (3). The same finite heat lemma applies to the five cyclic averages
and to the shears. The results are combined only after bounding each separately. -/

namespace MIPStar.Connes.Crown

open ThomGame.Analysis RootSOS Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {s β δ : ℝ} {n : ℕ}

/-- Finite power of the lazy channel. -/
abbrev heat (U : Fin h → UnitaryMatrix d) (n : ℕ) := matrixLazyMarkov U ^ n

/-- Uniform estimates for one power. -/
def Good (U : Fin h → UnitaryMatrix d) (n : ℕ) (s : ℝ) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 →
    hsNorm (X - heat U n X) ≤ 46 * Real.sqrt (cost U X) + s ∧
    Real.sqrt (cost U (heat U n X)) ≤ s

theorem good_of_gap [NeZero d] [NeZero h] {lam ε : ℝ} (U : Fin h → UnitaryMatrix d)
    (a : 1/512 ≤ lam) (b : lam ≤ 1) (c : 0 ≤ ε)
    (g : FiniteMatrixWeakGap U lam ε) (p : 0 < β) (q : β ≤ (2^100 : ℝ)⁻¹)
    (w : ε ≤ β^16) : Good U (heatSteps β) (heatError β) := by
  intro X hx
  rw [cost_egy, cost_egy]
  exact heat_uniform_sharp U a b c g p q w X hx

variable [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

omit [NeZero d] in
theorem heat_op (U : Fin h → UnitaryMatrix d) (n : ℕ) {X : CMatrix d}
    (h : matrixOpNorm X ≤ 1) : matrixOpNorm (heat U n X) ≤ 1 :=
  (matrixLazyMarkov_pow_matrixOpNorm_le U n X).trans h

omit [NeZero h] in
theorem heat_adj (U : Fin h → UnitaryMatrix d) (n : ℕ) (X Y : CMatrix d) :
    (metric d).dot (heat U n X) Y = (metric d).dot X (heat U n Y) := by
  induction n generalizing X Y with
  | zero => simp only [heat, pow_zero, Module.End.one_apply]
  | succ n ih =>
    have m (X Y : CMatrix d) : (metric d).dot (matrixLazyMarkov U X) Y =
        (metric d).dot X (matrixLazyMarkov U Y) := by
      rw [metric_complex, metric_complex, matrixLazyMarkov_pairing]
    rw [show heat U (n+1) X = matrixLazyMarkov U (heat U n X) by
          rw [heat, pow_succ', Module.End.mul_apply],
        m, ih, heat, heat, pow_succ, Module.End.mul_apply]

omit [NeZero d] in
theorem Good.single (g : Good U n s) {X : CMatrix d} (hx : matrixOpNorm X ≤ 1)
    (i : Fin h) {k : ℝ} (hk : 0 ≤ k) (hc : 4*(h : ℝ) ≤ k^2) :
    disp (U i) (heat U n X) ≤ k*s := by
  have a := (g X hx).2
  have t := cost_single U (heat U n X) i
  have r := mul_le_mul_of_nonneg_right hc (cost_pos U (heat U n X))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a hk)
  apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (cost_pos _ _)]
  exact t.trans r

namespace Base

variable {B : Base d}

theorem Inputs.heat_pair (g : B.Inputs δ)
    (p : 0 < β) (q : β ≤ (2^100 : ℝ)⁻¹) (w : 2^27*δ ≤ β^16) :
    Good B.powers (heatSteps β) (heatError β) ∧
      Good B.shears (heatSteps β) (heatError β) := by
  have t := g.pos
  have u : β ≤ 1 := q.trans (by norm_num)
  have v := pow_le_one₀ p.le u (n := 16)
  have k : 81920*(512*δ) ≤ 1 := by linarith only [v,w,t]
  exact ⟨good_of_gap _ (by norm_num) (by norm_num) (by positivity) (g.weak k) p q w,
    good_of_gap _ (by norm_num) (by norm_num) (by positivity)
      (shear_weak_gap B.shears (by positivity) g.shear_rows) p q (by linarith only [w,t])⟩

omit [NeZero d] in
theorem small_heat (g : Good B.powers n s) {X : CMatrix d}
    (hx : matrixOpNorm X ≤ 1) : B.Small (heat B.powers n X) (20*s) := by
  intro i
  have m := (g X hx).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (by norm_num))
  apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (cost_pos _ _)]
  linarith only [B.powers_single (heat B.powers n X) i, cost_pos B.powers (heat B.powers n X)]

/-- First smooth in the shear directions, then average the three rotations. -/
def middle (B : Base d) (n : ℕ) (X : CMatrix d) :=
  rotateMap B.r (heat B.shears n X)

omit [NeZero d] in
theorem other_heat (g : B.Inputs δ) (u : Good B.shears n s)
    {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) : B.Other (B.middle n X) (5*s+4*δ) := by
  have h (i : Fin 6) := u.single hx i (k := 5) (by norm_num) (by norm_num)
  exact g.averaged (heat_op _ _ hx) (h 0) (h 3) (h 4)

#print axioms Inputs.heat_pair
#print axioms other_heat

end Base
end
end MIPStar.Connes.Crown

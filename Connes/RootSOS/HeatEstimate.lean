module

public import Connes.RootSOS.HeatParams
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §2, iteration for an arbitrary finite ALT tuple. The only spectral
input is the quadratic inequality tested on contractions. No projection onto
an exact finite-coordinate commutant is needed. -/

namespace MIPStar.Connes.RootSOS

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator

variable {d h : ℕ} [NeZero d] [NeZero h]

/-- One iteration, with the change in square-root energy retained. -/
theorem heat_step (U : Fin h → UnitaryMatrix d) {lam ε : ℝ}
    (hlam : 1/512 ≤ lam) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - matrixLazyMarkov U X) ≤
      46 * (Real.sqrt (matrixCoordinateEnergy U X) -
        Real.sqrt (matrixCoordinateEnergy U (matrixLazyMarkov U X))) + Real.sqrt ε := by
  refine heat_scalar (matrixCoordinateEnergy_nonneg U _) (hsNorm_nonneg _) hε
    (finiteUCP_matrix_energy_drop U X) ?_
  exact (show matrixCoordinateEnergy U X / 512 ≤ lam * matrixCoordinateEnergy U X by
    linarith only [mul_le_mul_of_nonneg_right hlam (matrixCoordinateEnergy_nonneg U X)]).trans
      (hgap X hX)

/-- Telescope the one-step estimate. The final root energy appears with a minus sign. -/
theorem heat_path (U : Fin h → UnitaryMatrix d) {lam ε : ℝ}
    (hlam : 1/512 ≤ lam) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε) (n : ℕ) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - (matrixLazyMarkov U ^ n) X) ≤
      46 * (Real.sqrt (matrixCoordinateEnergy U X) -
        Real.sqrt (matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X))) +
          n * Real.sqrt ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Y := (matrixLazyMarkov U ^ n) X
    have hY : matrixOpNorm Y ≤ 1 :=
      (matrixLazyMarkov_pow_matrixOpNorm_le U n X).trans hX
    have step := heat_step U hlam hε hgap Y hY
    have tri : hsNorm (X - matrixLazyMarkov U Y) ≤
        hsNorm (X - Y) + hsNorm (Y - matrixLazyMarkov U Y) := by
      simpa only [sub_add_sub_cancel] using hsNorm_add_le (X-Y) (Y - matrixLazyMarkov U Y)
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ]
    refine (tri.trans (add_le_add ih step)).trans_eq ?_
    dsimp only [Y]
    ring

/-- The distance bound has coefficient 46 and only one copy of sqrt ε per step. -/
theorem heat_distance_sharp (U : Fin h → UnitaryMatrix d) {lam ε : ℝ}
    (hlam : 1/512 ≤ lam) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε) (n : ℕ) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - (matrixLazyMarkov U ^ n) X) ≤
      46 * Real.sqrt (matrixCoordinateEnergy U X) + n * Real.sqrt ε :=
  (heat_path U hlam hε hgap n X hX).trans
    (add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
      (by norm_num)) le_rfl)

/-- The requested power-of-two version of the distance estimate. -/
theorem heat_distance (U : Fin h → UnitaryMatrix d) {lam ε : ℝ}
    (hlam : 1/512 ≤ lam) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε) (n : ℕ) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - (matrixLazyMarkov U ^ n) X) ≤
      64 * Real.sqrt (matrixCoordinateEnergy U X) + (n : ℝ) * 64 * Real.sqrt ε := by
  refine (heat_distance_sharp U hlam hε hgap n X hX).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (Real.sqrt_nonneg _)

/-- A tunable step count and distance budget. The energy estimate may come
from any separate argument and no upper bound on the gap is required. -/
theorem heat_of_energy (U : Fin h → UnitaryMatrix d) {lam ε s : ℝ}
    (hlam : 1/512 ≤ lam) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε) (n : ℕ) (hd : n * Real.sqrt ε ≤ s)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1)
    (hb : Real.sqrt (matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X)) ≤ s) :
    hsNorm (X - (matrixLazyMarkov U ^ n) X) ≤
      46 * Real.sqrt (matrixCoordinateEnergy U X) + s ∧
    Real.sqrt (matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X)) ≤ s :=
  ⟨(heat_distance_sharp U hlam hε hgap n X hX).trans (add_le_add le_rfl hd), hb⟩

/-- Flexible numerical version, using the uniform exponential energy bound. -/
theorem heat_tuned (U : Fin h → UnitaryMatrix d) {lam ε β : ℝ}
    (hlam : 1/512 ≤ lam) (hlam1 : lam ≤ 1) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε) (n : ℕ)
    (hd : n * Real.sqrt ε ≤ heatError β)
    (hb : Real.sqrt (Real.exp (-(n : ℝ) * lam) + ε / lam) ≤ heatError β)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - (matrixLazyMarkov U ^ n) X) ≤
      46 * Real.sqrt (matrixCoordinateEnergy U X) + heatError β ∧
    Real.sqrt (matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X)) ≤ heatError β := by
  have hl : 0 < lam := by linarith
  exact heat_of_energy U hlam hε hgap n hd X hX
    ((Real.sqrt_le_sqrt (finiteUCP_weakGap_uniform_energy_exp U hl hlam1 hε hgap n X hX)).trans hb)

/-- FINITE2 §2. A logarithmic number of steps suffices for both errors. -/
theorem heat_uniform_sharp (U : Fin h → UnitaryMatrix d) {lam ε β : ℝ}
    (hlam : 1/512 ≤ lam) (hlam1 : lam ≤ 1) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε)
    (hβ : 0 < β) (hsmall : β ≤ (2^100 : ℝ)⁻¹) (htiny : ε ≤ β^16)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - (matrixLazyMarkov U ^ heatSteps β) X) ≤
      46 * Real.sqrt (matrixCoordinateEnergy U X) + heatError β ∧
    Real.sqrt (matrixCoordinateEnergy U ((matrixLazyMarkov U ^ heatSteps β) X)) ≤
      heatError β :=
  heat_tuned U hlam hlam1 hε hgap _ (heatSteps_distance hβ hsmall htiny)
    (heatSteps_energy hlam hβ hsmall htiny) X hX

/-- Uniform bounds in the coarser power-of-two convention. -/
theorem heat_uniform (U : Fin h → UnitaryMatrix d) {lam ε β : ℝ}
    (hlam : 1/512 ≤ lam) (hlam1 : lam ≤ 1) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε)
    (hβ : 0 < β) (hsmall : β ≤ (2^100 : ℝ)⁻¹) (htiny : ε ≤ β^16)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - (matrixLazyMarkov U ^ heatSteps β) X) ≤
      64 * Real.sqrt (matrixCoordinateEnergy U X) + heatError β ∧
    Real.sqrt (matrixCoordinateEnergy U ((matrixLazyMarkov U ^ heatSteps β) X)) ≤
      heatError β := by
  obtain ⟨a,b⟩ := heat_uniform_sharp U hlam hlam1 hε hgap hβ hsmall htiny X hX
  exact ⟨a.trans (add_le_add (mul_le_mul_of_nonneg_right
    (by norm_num) (Real.sqrt_nonneg _)) le_rfl), b⟩

#print axioms heat_path
#print axioms heat_distance
#print axioms heat_distance_sharp
#print axioms heat_tuned
#print axioms heat_uniform_sharp
#print axioms heat_uniform

end MIPStar.Connes.RootSOS

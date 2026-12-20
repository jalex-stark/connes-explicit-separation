import Connes.Phase3Obstruction.BirchDistance

/-! Work on the original five generators, passing to their
cyclic powers only during heating. TightOrbit bounds the distance
and Quad gives the reverse comparison after the heat step. -/
namespace MIPStar.Connes.Phase3Obstruction.Birch
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound)

open Ray (Regular)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 660000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}


theorem earlyFive (hr : r ≤ 63) (g : Regular B δ) (hd : 2048*δ ≤ tiny (r+11)) (u₁ : Bound B.powers ((5/16*tiny (r+11)))) (hn : n = 2280) : Paired B.H (tiny (r+9)) := by
  have hc := SixGap.powers_le B
  have z : 4*tiny (r+11) = tiny (r+9) := by simpa only [show (2:ℝ)^2=4 by norm_num] using tiny_shift (r+9) 2
  refine ⟨matrixMarkovPowerCP B.powers n,matrixLazyMarkov_pow_one _ _,
    matrixLazyMarkov_pow_trace _ _,⟨(tiny_pos _).le,?_,?_⟩,Heat.Bound.first_pair (by omega) hc⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    have a := compactSeries g.series X hx
    rw [total_eq] at a
    have hp := g.oa.pos
    have hδ := pow_le_pow_left₀ (show 0 ≤ 2048*δ by positivity) hd 2
    have l := Comet.short B.powers 1140 X
    rw [show 1140+1140=n from hn.symm] at l
    have ht := (tiny_pos (r+11)).le
    have f : hsNorm (X - heat B.powers n X) ≤ 38*Real.sqrt (cost B.powers X) := by
      have w := Model.heatCost B.powers X X 1140
      rw [pot_start,Nat.cast_ofNat] at w
      have v := Accel.pot_bound X (heat B.powers 1140 X)
      rw [length_sq,Form.sub,metric_self] at l
      apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
      linarith only [w,v,l,Real.sq_sqrt (cost_pos B.powers X),cost_pos B.powers X]
    change hsNorm (X - heat B.powers n X) ≤ 256*Real.sqrt (cost B.H X) + tiny (r+9)
    apply f.trans
    rw [← z]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [a,hδ,Real.sq_sqrt (cost_pos B.powers X),Real.sq_sqrt (cost_pos B.H X),
      cost_pos B.H X, sq_nonneg δ, mul_nonneg (Real.sqrt_nonneg (cost B.H X)) ht]
  · intro X hx
    rw [← cost_egy]
    have ht := (tiny_pos (r+11)).le
    have m := Ember.settled hn.ge u₁ (by omega) hx
    have l := quadLamps g.series.eq (heat B.powers n X)
    rw [total_eq] at l
    change Real.sqrt (cost B.H (heat B.powers n X)) ≤ tiny (r+9)
    rw [← z]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [m,l,sq_nonneg (tiny (r+11))]⟩

#print axioms earlyFive
end MIPStar.Connes.Phase3Obstruction.Birch

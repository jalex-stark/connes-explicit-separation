import Connes.Phase3Obstruction.EmberDistance

/-! Run one initial estimate, then eight estimates that use the
small lamp energy from the preceding cycle. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound)

open Ray (Regular)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 660000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}


theorem earlyFive (hr : r ≤ 63) (g : Control B δ (r+11)) (u₁ : Bound B.powers ((5/16*tiny (r+11)))) (hn : n = 2280) : Paired B.H (tiny (r+5)) := by
  have hc := SixGap.powers_le B
  have z : 64*tiny (r+11) = tiny (r+5) := by simpa only [show (2:ℝ)^6=64 by norm_num] using tiny_shift (r+5) 6
  refine ⟨matrixMarkovPowerCP B.powers n,matrixLazyMarkov_pow_one _ _,
    matrixLazyMarkov_pow_trace _ _,⟨(tiny_pos _).le,?_,?_⟩,Heat.Bound.first_pair (by omega) hc⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    have a := hc X
    rw [cost_sum] at a
    norm_num at a
    have p : Real.sqrt (cost B.powers X) ≤ 12*Real.sqrt (cost B.H X) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by
        linarith only [a,cost_pos B.H X,Real.sq_sqrt (cost_pos B.H X)]⟩
    have a := Steep.capAt (n:=1140) u₁ X hx 570 (by decide)
    rw [Nat.cast_ofNat] at a
    have l := Comet.short B.powers 1140 X
    rw [show 1140+1140=n from hn.symm] at l
    have ht := (tiny_pos (r+11)).le
    have e : hsNorm (X - heat B.powers n X) ≤ 8*Real.sqrt (cost B.powers X) + 77*tiny (r+11) := by
      apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
      linarith only [a,l,Real.sq_sqrt (cost_pos B.powers X),cost_pos B.powers X,
        sq_nonneg (tiny (r+11)),mul_nonneg (Real.sqrt_nonneg (cost B.powers X)) ht]
    have f : hsNorm (X - heat B.powers n X) ≤ 38*Real.sqrt (cost B.powers X) := by
      have w := Model.heatCost B.powers X X 1140
      rw [pot_start,Nat.cast_ofNat] at w
      have v := Accel.pot_bound X (heat B.powers 1140 X)
      rw [length_sq,Form.sub,metric_self] at l
      apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
      linarith only [w,v,l,Real.sq_sqrt (cost_pos B.powers X),cost_pos B.powers X]
    change hsNorm (X - heat B.powers n X) ≤ 256*Real.sqrt (cost B.H X) + tiny (r+5)
    linarith only [e,f,p,Real.sqrt_nonneg (cost B.H X),z,ht]
  · intro X hx
    rw [← cost_egy]
    have ht := (tiny_pos (r+11)).le
    have m := settled hn.ge u₁ (by omega) hx
    have t : Real.sqrt (cost B.powers (heat B.powers n X)) ≤ 15*(5/16*tiny (r+11)) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by linarith only [m,sq_nonneg ((5/16*tiny (r+11)))]⟩
    have l := g.a.after t
    rw [total_eq] at l
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*(5/16*tiny (r+11)) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by
        linarith only [l,sq_nonneg ((5/16*tiny (r+11)))]⟩
    exact b.trans (by linarith only [z,ht])

#print axioms earlyFive
end MIPStar.Connes.Phase3Obstruction.Ember

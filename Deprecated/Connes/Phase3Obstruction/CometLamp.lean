import Connes.Phase3Obstruction.CometLength
import Deprecated.Connes.Phase3Obstruction.MercuryMain

/-! Use the improved doubled-time comparison for lamp-only
smoothing, following the earlier five-entry pairing proof. -/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound capAt heatSquared)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem earlyFive (hr : r ≤ 63) (g : Control B δ (r+12)) (u₁ : Bound B.powers (tiny (r+12+1))) (hn : n = 2280) : Paired B.H (tiny (r+5)) := by
  have hc := SixGap.powers_le B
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
    have l := short B.powers 1140 X
    rw [show 1140+1140=n from hn.symm] at l
    have e : hsNorm (X - heat B.powers n X) ≤ 15*Real.sqrt (cost B.powers X) + 256*tiny (r+12+1) := by
      have ht := (tiny_pos (r+12+1)).le
      apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
      linarith only [a,l,Real.sq_sqrt (cost_pos B.powers X),cost_pos B.powers X,
        sq_nonneg (tiny (r+12+1)),mul_nonneg (Real.sqrt_nonneg (cost B.powers X)) ht]
    have u := e
    exact u.trans (add_le_add
      (by linarith only [p,Real.sqrt_nonneg (cost B.H X)]) (by rw [show (256:ℝ) = 2^8 by norm_num]; exact tiny_mul (by omega)))
  · intro X hx
    rw [← cost_egy]
    have m := settled hn.ge u₁ (by omega) hx
    have t : Real.sqrt (cost B.powers (heat B.powers n X)) ≤ 15*tiny (r+12+1) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by linarith only [m,sq_nonneg (tiny (r+12+1))]⟩
    have l := g.a.after t
    rw [total_eq] at l
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+12+1) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+12+1))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

end MIPStar.Connes.Phase3Obstruction.Comet

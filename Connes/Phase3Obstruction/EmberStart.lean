import Connes.Phase3Obstruction.EmberCross

/-! Retain the three shear displacements as in TangentTurn before
using Cauchy–Schwarz. The cyclic average makes all four positions
at most 19 times the coarse scale. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open AltPort Crown Weighted Heat Finset ConnesSeven
open Ray (Regular)
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

open Flint (Shift decay cumulative)
section
variable {h : ℕ} [NeZero h] {U : Fin h → UnitaryMatrix d}

theorem heatSquared
    (hn : 5600 = n) (g : Shift U (3/5*tiny s)) (hr : s ≤ 75)
    {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    cost U (heat U n X) ≤ 40*tiny s^2 := by
  have m : cost U X ≤ 1 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      ((pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_le_matrixOpNorm X).trans hx) 2).trans_eq
        (one_pow _))
  have e : (105/107:ℝ)^n ≤ (tiny s)^2 := by
    rw [tiny_pow]
    exact (decay hn).trans (tiny_anti (by omega))
  have a := mul_le_of_le_one_right (show (0:ℝ) ≤ (105/107)^n by positivity)
    (show cost U X - 106*(3/5*tiny s)^2 ≤ 1 by linarith only [m,sq_nonneg (tiny s)])
  linarith only [cumulative g X hx n,a,e,sq_nonneg (tiny s)]

end

theorem start (g : Regular B δ) (v₁ : Shift B.shears (3/5*tiny s))
    (hn : n = 5600) (hl : s ≤ 75) (hd : 2048*δ ≤ tiny s) {Z : CMatrix d}
    (hz : matrixOpNorm Z ≤ 1) (i : Fin 4) :
    disp (B.G (Fin.natAdd 5 i)) (B.half n Z) ≤ 19*tiny s := by
  let W := heat B.shears n Z
  have hw : matrixOpNorm W ≤ 1 := heat_op _ _ hz
  have hp := (tiny_pos s).le
  have p := g.oa.pos
  have m : disp B.t W^2 + disp B.u W^2 + disp B.v W^2 ≤ 24*(40*tiny s^2) := by
    have t := cost_sum B.shears W
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at t
    change disp B.t W ^ 2 + (disp B.p W ^ 2 + (disp B.q W ^ 2 +
      (disp B.u W ^ 2 + (disp B.v W ^ 2 + disp (ck B.v B.t) W ^ 2)))) =
        4*6*cost B.shears W at t
    linarith only [t,heatSquared hn.symm v₁ hl hz,sq_nonneg (disp B.p W),sq_nonneg (disp B.q W),
      sq_nonneg (disp (ck B.v B.t) W)]
  have k : disp B.t W + disp B.u W + disp B.v W ≤ 54*tiny s := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [m,sq_nonneg (disp B.t W-disp B.u W),sq_nonneg (disp B.t W-disp B.v W),
      sq_nonneg (disp B.u W-disp B.v W),sq_nonneg (tiny s)]
  have pu : disp (ad B.r B.u) W ≤ disp B.v W+2*(2*δ) := (ad_twice g.cyc B.t).disp hw
  have pv : disp (ad B.r⁻¹ B.v) W ≤ disp B.u W+2*(2*δ) := (ad_twice' g.cyc B.t).disp hw
  fin_cases i
  · exact (rotate_fixed B.r g.cyc hw).trans (by linarith only [hd,hp])
  · have a := Tangent.turn B.r B.t W
    change _ ≤ disp B.t W + disp B.u W + disp B.v W at a
    change disp B.t (rotateMap B.r W) ≤ _
    linarith only [a,k,hp]
  · have a := Tangent.turn B.r B.u W
    rw [show ad B.r⁻¹ B.u = B.t by rw [Six.u,ad_cancel']] at a
    change disp B.u (rotateMap B.r W) ≤ _
    linarith only [a,k,pu,hd,p]
  · have a := Tangent.turn B.r B.v W
    rw [show ad B.r B.v = B.t by rw [Six.v,ad_cancel]] at a
    change disp B.v (rotateMap B.r W) ≤ _
    linarith only [a,k,pv,hd,p]

#print axioms start
end MIPStar.Connes.Phase3Obstruction.Ember

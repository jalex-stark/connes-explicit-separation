import Connes.Phase3Obstruction.SundialInput

/-! Retain the three shear displacements as in TangentTurn before
using Cauchy–Schwarz. The cyclic average makes all four positions
at most 32 times the coarse scale. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Weighted Heat Finset ConnesSeven
open Ray (Regular)
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

variable {k u : ℕ} {q : ℝ}

theorem start (g : Regular B δ) (hd : 1024*δ ≤ q) {Z : CMatrix d}
    (hz : matrixOpNorm Z ≤ 1) (he : Real.sqrt (cost B.G Z) ≤ u*q)
    (hn : 23*u^2 ≤ 19*2^(3*k)) (i : Fin 4) :
    disp (B.G (Fin.natAdd 5 i)) (B.half (ticks k) Z) ≤ 32*q := by
  let W := heat B.shears (ticks k) Z
  have hw : matrixOpNorm W ≤ 1 := heat_op _ _ hz
  have hp : 0 ≤ q := by linarith only [g.oa.pos,hd]
  have lo : cost B.shears Z ≤ 23*u^2*q^2 := by
    linarith only [input B Z,(Real.sqrt_le_iff.mp he).2]
  have p := g.oa.pos
  have m : disp B.t W^2 + disp B.u W^2 + disp B.v W^2 ≤ 24*(125*q^2) := by
    have t := cost_sum B.shears W
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at t
    change disp B.t W ^ 2 + (disp B.p W ^ 2 + (disp B.q W ^ 2 +
      (disp B.u W ^ 2 + (disp B.v W ^ 2 + disp (ck B.v B.t) W ^ 2)))) =
        4*6*cost B.shears W at t
    linarith only [t,cooled (fast g hd) hz lo hn,sq_nonneg (disp B.p W),sq_nonneg (disp B.q W),
      sq_nonneg (disp (ck B.v B.t) W)]
  have k : disp B.t W + disp B.u W + disp B.v W ≤ 95*q := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [m,sq_nonneg (disp B.t W-disp B.u W),sq_nonneg (disp B.t W-disp B.v W),
      sq_nonneg (disp B.u W-disp B.v W),sq_nonneg q]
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
end MIPStar.Connes.Phase3Obstruction.Sundial

import Connes.Phase3Obstruction.FlintCross

/-! Retain the three shear displacements as in TangentTurn before
using Cauchy–Schwarz. The cyclic average makes all four positions
at most 24 times the coarse scale. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open AltPort Crown Weighted Heat Finset ConnesSeven
open Ray (Regular)
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem start (g : Regular B δ) (v₁ : Shift B.shears (4/5*tiny s))
    (hn : n = 5600) (hl : s ≤ 75) (hd : 4096*δ ≤ tiny s) {Z : CMatrix d}
    (hz : matrixOpNorm Z ≤ 1) (i : Fin 4) :
    disp (B.G (Fin.natAdd 5 i)) (B.half n Z) ≤ 24*tiny s := by
  let W := heat B.shears n Z
  have hw : matrixOpNorm W ≤ 1 := heat_op _ _ hz
  have hp := (tiny_pos s).le
  have p := g.oa.pos
  have m : disp B.t W^2 + disp B.u W^2 + disp B.v W^2 ≤ 24*(69*tiny s^2) := by
    have t := cost_sum B.shears W
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at t
    change disp B.t W ^ 2 + (disp B.p W ^ 2 + (disp B.q W ^ 2 +
      (disp B.u W ^ 2 + (disp B.v W ^ 2 + disp (ck B.v B.t) W ^ 2)))) =
        4*6*cost B.shears W at t
    linarith only [t,heatSquared hn.symm v₁ hl hz,sq_nonneg (disp B.p W),sq_nonneg (disp B.q W),
      sq_nonneg (disp (ck B.v B.t) W)]
  have k : disp B.t W + disp B.u W + disp B.v W ≤ 71*tiny s := by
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
end MIPStar.Connes.Phase3Obstruction.Flint

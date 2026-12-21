import Deprecated.Connes.Phase3Obstruction.OrientedGap
import Deprecated.Connes.Phase3Obstruction.Heat30

/-!
Keep the coefficient 17/24 from the three commutators of
CrownCompare. Weight the two terms of CompactSeries.compactReach
in the ratio 3/4, giving a shorter reach with the same additive cost.
-/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open AltPort Crown Weighted Heat Finset ConnesSeven
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 820000
set_option maxRecDepth 12000
variable {d n s : ℕ} {B : Six d} {δ : ℝ}

theorem smallShears (B : Base d) (X : CMatrix d) :
    24*cost B.shears X ≤ 17*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) := by
  have cs (x y : UnitaryMatrix d) :
      disp (ck x y) X ^ 2 ≤ 8*(disp x X ^ 2 + disp y X ^ 2) := by
    apply (pow_le_pow_left₀ (disp_pos _ _) (disp_ck x y X) 2).trans
    linarith only [sq_nonneg (disp x X - disp y X)]
  have l := cost_sum B.shears X
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at l
  change disp B.t X ^ 2 + (disp (ck B.t B.u) X ^ 2 + (disp (ck B.u B.v) X ^ 2 +
    (disp B.u X ^ 2 + (disp B.v X ^ 2 + disp (ck B.v B.t) X ^ 2)))) =
      4 * 6 * cost B.shears X at l
  linarith only [l,cs B.t B.u,cs B.u B.v,cs B.v B.t]

variable [NeZero d]
theorem reach (g : Control B δ s) (hn : n = 2^14)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    length B.powers n (B.half n X) ≤ 111*Real.sqrt (cost B.G X) + 3700*tiny s := by
  have b : hsNorm (X-B.half n X)^2 ≤ length B.shears n X^2+disp B.r X^2/2 := by
    have c := distanceHeat B.shears n X X
    rw [sub_self,hsNorm_zero] at c
    rw [Six.half]
    linarith only [c,distanceRotate B.r X (heat B.shears n X)]
  have hp := tiny_pos s
  have u := compactSeries g.a X hx
  rw [total_eq] at u
  have hd := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
    (g.a.order 0).pos) g.hd 2
  have hs : 24*cost B.shears X ≤ 17*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) :=
    smallShears ⟨1,B.r,B.t,1⟩ X
  apply (Heat.move B.powers n (B.half n X) X).trans
  apply (sq_le_sq₀ (add_nonneg (length_pos _ _ _) (hsNorm_nonneg _)) (by positivity)).mp
  linarith only [b,sq_nonneg (3*length B.powers n X-4*hsNorm (X-B.half n X)),
    shortSquared hn g.u X hx,shortSquared hn g.v X hx,
    SixGap.split_cost B X,hs,u,hd,cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),
    cost_pos B.G X,sq_nonneg (tiny s),Real.sq_sqrt (cost_pos B.G X),
    mul_nonneg (Real.sqrt_nonneg (cost B.G X)) hp.le]

theorem cross (g : Control B δ s) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) (i : Fin 4) {L : ℝ} (hl : L ≤ 10800)
    (hm : length B.powers n (act (B.G (Fin.natAdd 5 i))⁻¹ (B.channel n X)) ≤ L*tiny s) :
    disp (B.G (Fin.natAdd 5 i)) (B.channel n X)^2 ≤
      222*(L+100)*Real.sqrt (cost B.G X)*tiny s + 123600000*(tiny s)^2 := by
  have hp := (tiny_pos s).le
  have u := g.start hn X hx i
  have b := reach g hn X hx
  have t := mul_le_mul u b (length_pos _ _ _) (by positivity)
  have y := mul_le_mul b hm (length_pos _ _ _) (by positivity)
  have k := oneSided (B.G (Fin.natAdd 5 i)) (X:=B.half n X) (n:=n) (U:=B.powers)
  rw [Six.channel_eq] at y ⊢
  linarith only [k,t,y,pow_le_pow_left₀ (disp_pos _ _) u 2,sq_nonneg (tiny s),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (tiny s))]

#print axioms cross
end MIPStar.Connes.Phase3Obstruction.Oriented

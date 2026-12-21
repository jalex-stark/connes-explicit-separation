import Deprecated.Connes.Phase3Obstruction.ScaleBound

/-! On the first step apply the two quadratic forms at weight 4/3.
Later steps start at a point where the lamp energy is already small. -/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open AltPort Crown Weighted Heat Finset ConnesSeven
open Steep (Bound)
set_option maxHeartbeats 860000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem start (g : Control B δ s) (v₁ : Shift B.shears (tiny s)) (hn : n = 2^14) {Z : CMatrix d}
    (hz : matrixOpNorm Z ≤ 1) (i : Fin 4) :
    disp (B.G (Fin.natAdd 5 i)) (B.half n Z) ≤ 51*tiny s := by
  let W := heat B.shears n Z
  have hw : Real.sqrt (cost B.shears W) ≤ (101/10)*tiny s := by
    have hp := tiny_pos s
    apply Real.sqrt_le_iff.mpr
    have h : cost B.shears W ≤ 101*tiny s^2 := heatSquared hn.symm v₁ g.lim hz
    exact ⟨by positivity,by linarith only [h,sq_nonneg (tiny s)]⟩
  have a (j : Fin 6) : disp (B.shears j) W ≤ (101/2)*tiny s := by
    have u := disp_le_sqrt B.shears W j (k:=5) (by norm_num) (by norm_num)
    change Real.sqrt (cost B.shears W) ≤ _ at hw
    linarith only [hw,u]
  have y := g.avg (heat_op _ _ hz) (a 0) (a 3) (a 4)
  have t : (101/2)*tiny s+4*δ ≤ 51*tiny s := by linarith only [g.hd,tiny_pos s]
  fin_cases i
  · exact y.1.trans t
  · exact y.2.1.trans t
  · exact y.2.2.1.trans t
  · exact y.2.2.2.trans t

theorem reach (g : Control B δ s) (v₁ : Shift B.shears (tiny s)) (u₁ : Bound B.powers (tiny (s+1))) (hn : n = 2^14)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    length B.powers n (B.half n X) ≤ 65*Real.sqrt (cost B.G X) + 2200*tiny s := by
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
  have hs : 24*cost B.shears X ≤ 15*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) :=
    Fare.shears ⟨1,B.r,B.t,1⟩ X
  apply (Heat.move B.powers n (B.half n X) X).trans
  apply (sq_le_sq₀ (add_nonneg (length_pos _ _ _) (hsNorm_nonneg _)) (by positivity)).mp
  linarith only [b,sq_nonneg (4*length B.powers n X-3*hsNorm (X-B.half n X)),
    Steep.shortSquared hn u₁ X hx,shortSquared hn v₁ X hx,
    congrArg (fun z : ℝ => z^2) (tiny_shift s 1),
    SixGap.split_cost B X,hs,u,hd,cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),
    cost_pos B.G X,sq_nonneg (tiny s),Real.sq_sqrt (cost_pos B.G X),
    mul_nonneg (Real.sqrt_nonneg (cost B.G X)) hp.le]

theorem warm (_g : Control B δ s) (v₁ : Shift B.shears (tiny s))
    (u₁ : Bound B.powers (tiny (s+1))) (hn : n = 2^14)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (h : cost B.powers X ≤ 43*tiny (s+1)^2) :
    length B.powers n (B.half n X) ≤ 48*Real.sqrt (cost B.G X) + 2200*tiny s := by
  have b : hsNorm (X-B.half n X)^2 ≤ length B.shears n X^2+disp B.r X^2/2 := by
    have c := distanceHeat B.shears n X X
    rw [sub_self,hsNorm_zero] at c
    rw [Six.half]
    linarith only [c,distanceRotate B.r X (heat B.shears n X)]
  have hp := tiny_pos s
  have hs : 24*cost B.shears X ≤ 15*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) :=
    Fare.shears ⟨1,B.r,B.t,1⟩ X
  have m : length B.powers n X ≤ 420*tiny s := by
    apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
    linarith only [Steep.shortSquared hn u₁ X hx,h,sq_nonneg (tiny s),
      congrArg (fun z : ℝ => z^2) (tiny_shift s 1)]
  have a : hsNorm (X - B.half n X) ≤ 48*Real.sqrt (cost B.G X) + 1300*tiny s := by
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    linarith only [b,shortSquared hn v₁ X hx,SixGap.split_cost B X,hs,
      cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),cost_pos B.G X,
      sq_nonneg (tiny s),Real.sq_sqrt (cost_pos B.G X),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) hp.le]
  apply (Heat.move B.powers n (B.half n X) X).trans
  linarith only [a,m,hp]

theorem cross (g : Control B δ s) (v₁ : Shift B.shears (tiny s)) (hn : n = 2^14)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (c : ℕ)
    (b : length B.powers n (B.half n X) ≤ c*Real.sqrt (cost B.G X) + 2200*tiny s)
    (i : Fin 4) {L : ℝ} (hl : L ≤ 680)
    (hm : length B.powers n (act (B.G (Fin.natAdd 5 i))⁻¹ (B.channel n X)) ≤ L*tiny s) :
    disp (B.G (Fin.natAdd 5 i)) (B.channel n X)^2 ≤
      2*(c:ℝ)*(L+51)*Real.sqrt (cost B.G X)*tiny s + 3300000*(tiny s)^2 := by
  have hp := (tiny_pos s).le
  have u := start g v₁ hn hx i
  have t := mul_le_mul u b (length_pos _ _ _) (by positivity)
  have y := mul_le_mul b hm (length_pos _ _ _) (by positivity)
  have k := oneSided (B.G (Fin.natAdd 5 i)) (X:=B.half n X) (n:=n) (U:=B.powers)
  rw [Six.channel_eq] at y ⊢
  linarith only [k,t,y,pow_le_pow_left₀ (disp_pos _ _) u 2,sq_nonneg (tiny s),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (tiny s))]

#print axioms cross
end MIPStar.Connes.Phase3Obstruction.Scale

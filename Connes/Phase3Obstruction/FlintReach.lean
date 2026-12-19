import Connes.Phase3Obstruction.FlintStart

/-! Use the shorter time and lower lamp cost in the two estimates from ScaleReach. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open AltPort Crown Weighted Heat Finset ConnesSeven
open Steep (Bound)
set_option maxHeartbeats 860000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem lampShort {q : ℝ} {h : ℕ} [NeZero h] {U : Fin h → UnitaryMatrix d}
    (hn : n = 5600) (g : Bound U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    length U n X ^ 2 ≤ 44 * cost U X + 235200*q^2 := by
  have a := Steep.capAt (m:=2800) g X hx (hn.trans (by decide))
  rw [Nat.cast_ofNat] at a
  linarith only [a]

theorem reach (g : Control B δ s) (v₁ : Shift B.shears (4/5*tiny s)) (u₁ : Bound B.powers (tiny (s+2))) (hn : n = 5600)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    length B.powers n (B.half n X) ≤ 70*Real.sqrt (cost B.G X) + 900*tiny s := by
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
    lampShort hn u₁ X hx,shortSquared hn v₁ X hx,
    congrArg (fun z : ℝ => z^2) (tiny_shift s 2),
    SixGap.split_cost B X,hs,u,hd,cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),
    cost_pos B.G X,sq_nonneg (tiny s),Real.sq_sqrt (cost_pos B.G X),
    mul_nonneg (Real.sqrt_nonneg (cost B.G X)) hp.le]

theorem warm (_g : Control B δ s) (v₁ : Shift B.shears (4/5*tiny s))
    (u₁ : Bound B.powers (tiny (s+2))) (hn : n = 5600)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (h : cost B.powers X ≤ 43*tiny (s+2)^2) :
    length B.powers n (B.half n X) ≤ 50*Real.sqrt (cost B.G X) + 900*tiny s := by
  have b : hsNorm (X-B.half n X)^2 ≤ length B.shears n X^2+disp B.r X^2/2 := by
    have c := distanceHeat B.shears n X X
    rw [sub_self,hsNorm_zero] at c
    rw [Six.half]
    linarith only [c,distanceRotate B.r X (heat B.shears n X)]
  have hp := tiny_pos s
  have hs : 24*cost B.shears X ≤ 15*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) :=
    Fare.shears ⟨1,B.r,B.t,1⟩ X
  have m : length B.powers n X ≤ 130*tiny s := by
    apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
    linarith only [lampShort hn u₁ X hx,h,sq_nonneg (tiny s),
      congrArg (fun z : ℝ => z^2) (tiny_shift s 2)]
  have a : hsNorm (X - B.half n X) ≤ 50*Real.sqrt (cost B.G X) + 640*tiny s := by
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    linarith only [b,shortSquared hn v₁ X hx,SixGap.split_cost B X,hs,
      cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),cost_pos B.G X,
      sq_nonneg (tiny s),Real.sq_sqrt (cost_pos B.G X),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) hp.le]
  apply (Heat.move B.powers n (B.half n X) X).trans
  linarith only [a,m,hp]

#print axioms reach
#print axioms warm
end MIPStar.Connes.Phase3Obstruction.Flint

import Connes.Phase3Obstruction.CompactSeries
import Deprecated.Connes.Phase3Obstruction.Minor

/-! Declarations formerly in `Connes.Phase3Obstruction.CompactSeries` that no main theorem uses. -/

/-! Consequences of the shorter series bound. In particular nine
cycles now fit inside the squared distance allowance. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 710000
set_option maxRecDepth 12000
variable {d h n s : ℕ} [NeZero d] [NeZero h] {B : Six d} {δ : ℝ}

theorem compactPair (g : Control B δ s) (hn : n = 2^14)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    length B.powers n X ^ 2 + length B.shears n X ^ 2 + disp B.r X ^ 2/2 ≤
      7272*cost B.G X + 6600000*tiny s ^ 2 := by
  have u := compactSeries g.a X hx
  rw [total_eq] at u
  have hd := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
    (g.a.order 0).pos) g.hd 2
  linarith only [shortSquared hn g.u X hx, shortSquared hn g.v X hx,
    SixGap.split_cost B X,SixGap.shears_le B X,u,hd,cost_pos B.H X,
    sq_nonneg (disp B.r X),sq_nonneg (tiny s)]

theorem compactDistance (g : Control B δ s) (hn : n = 2^14)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm (X - Crown.chain (B.channel n) j X)^2 ≤
      j * (7272 * cost B.G X + 6600000 * tiny s ^ 2) := by
  induction j with
  | zero =>
    change hsNorm (X-X)^2 ≤ _
    rw [sub_self,hsNorm_zero,Nat.cast_zero,zero_mul,zero_pow (by decide)]
  | succ j ih =>
    rw [chain_last,Nat.cast_succ,add_mul,one_mul]
    let Y := Crown.chain (B.channel n) j X
    have a := distanceHeat B.powers n X (rotateMap B.r (heat B.shears n Y))
    have b := distanceRotate B.r X (heat B.shears n Y)
    have c := distanceHeat B.shears n X Y
    rw [Six.channel_eq,Six.half]
    unfold Y at a b c
    linarith only [a,b,c,ih,compactPair g hn X hx]

theorem compactReach (g : Control B δ s) (hn : n = 2^14)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    length B.powers n (B.half n X) ≤ 121*Real.sqrt (cost B.G X) + 3700*tiny s := by
  have b : hsNorm (X-B.half n X)^2 ≤ length B.shears n X^2+disp B.r X^2/2 := by
    have c := distanceHeat B.shears n X X
    rw [sub_self,hsNorm_zero] at c
    rw [Six.half]
    linarith only [c,distanceRotate B.r X (heat B.shears n X)]
  have hp := tiny_pos s
  apply (Heat.move B.powers n (B.half n X) X).trans
  apply (sq_le_sq₀ (add_nonneg (length_pos _ _ _) (hsNorm_nonneg _)) (by positivity)).mp
  linarith only [b,compactPair g hn X hx,sq_nonneg (length B.powers n X - hsNorm (X-B.half n X)),
    cost_pos B.G X,sq_nonneg (tiny s),Real.sq_sqrt (cost_pos B.G X),
    mul_nonneg (Real.sqrt_nonneg (cost B.G X)) hp.le]

#print axioms compactReach
#print axioms compactDistance
end MIPStar.Connes.Phase3Obstruction

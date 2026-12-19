import Connes.Phase3Obstruction.ChainTight
import Connes.Phase3Obstruction.Minor
import Connes.Phase3Obstruction.Firm

/-! Consequences of the shorter series bound. In particular nine
cycles now fit inside the squared distance allowance. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 710000
set_option maxRecDepth 12000
variable {d h n s : ℕ} [NeZero d] [NeZero h] {B : Six d} {δ : ℝ}

omit [NeZero d] in
theorem compactSeries {L : Fin 5 → UnitaryMatrix d} {U : Fin 95 → UnitaryMatrix d}
    (a : Series L U δ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    cost U X ≤ 96/100*totalFive L X + 22000*δ^2 := by
  have u (i : Fin 5) : disp (L i ^ 19) X ≤ 2*δ := by
    have k := (a.order i).disp hx
    have v := disp_pow (L i) 0 X
    rw [pow_zero,Nat.cast_zero,zero_mul] at v
    linarith only [k,v]
  have p (i : Fin 5) : (∑ j : F, disp (L i ^ j.val) X^2) ≤
      364*disp (L i) X^2 + 1600000*δ^2 := by
    linarith only [tightOrbit (L i) X,pow_le_pow_left₀ (disp_pos _ _) (u i) 2]
  have t := sum_le_sum (s:=univ) (fun i _ => p i)
  rw [← a.eq (fun z => disp z X ^ 2),sum_add_distrib,← mul_sum,cost_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_ofNat] at t
  unfold totalFive
  linarith only [t,show 0 ≤ ∑ i, disp (L i) X ^ 2 from sum_nonneg fun _ _ => sq_nonneg _,
    sq_nonneg δ]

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

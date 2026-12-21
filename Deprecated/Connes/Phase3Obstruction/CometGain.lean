import Deprecated.Connes.Phase3Obstruction.CometTotal

/-! Sum the joint pairing with the original lamp estimate.
Track the two tolerances in the nine-step movement estimate. -/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open Variance (Bridges)
open Steep (Bound)
open AltPort Crown Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem gain (g : Control B δ s) (v₁ : Scale.Shift B.shears (tiny s))
    (u₁ : Bound B.powers (tiny (s+1))) (p : Bridges B δ)
    (hd : 2048*δ ≤ tiny (s+1)) (hl : s+1 ≤ 76)
    (hn : n = 2^14) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (c : ℕ)
    (b : length B.powers n (B.half n X) ≤ c*Real.sqrt (cost B.G X) + 2200*tiny s) :
    cost B.G (B.channel n X) ≤
      74*(c:ℝ)*Real.sqrt (cost B.G X)*tiny s + 220000*tiny s^2 := by
  let Y := B.channel n X
  have a := g.a.after (g.lamp_energy hn X hx)
  have u := total g v₁ u₁ p hd hl hn X hx
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  simp only [first,Nat.cast_ofNat] at t
  unfold totalFive at a
  dsimp only [Y] at t
  dsimp only at u
  linarith only [t,a,u,sq_nonneg (tiny s),mul_le_mul_of_nonneg_right b (tiny_pos s).le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos s).le)]

theorem pair (g : Control B δ s) (v₁ : Scale.Shift B.shears (tiny s))
    (u₁ : Bound B.powers (tiny (s+1))) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    length B.powers n X ^ 2 + length B.shears n X ^ 2 + disp B.r X ^ 2/2 ≤
      2304*cost B.G X + 1820000*tiny s ^ 2 := by
  have u := compactSeries g.a X hx
  rw [total_eq] at u
  have hd := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
    (g.a.order 0).pos) g.hd 2
  have hs : 24*cost B.shears X ≤ 15*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) :=
    Fare.shears ⟨1,B.r,B.t,1⟩ X
  linarith only [Steep.shortSquared hn u₁ X hx,Scale.shortSquared hn v₁ X hx,
    congrArg (fun z : ℝ => z^2) (tiny_shift s 1),SixGap.split_cost B X,hs,u,hd,
    cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),cost_pos B.G X,sq_nonneg (tiny s)]

theorem distance (g : Control B δ s) (v₁ : Scale.Shift B.shears (tiny s))
    (u₁ : Bound B.powers (tiny (s+1))) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm (X - Crown.chain (B.channel n) j X)^2 ≤
      j * (2304 * cost B.G X + 1820000 * tiny s ^ 2) := by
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
    linarith only [a,b,c,ih,pair g v₁ u₁ hn X hx]

#print axioms gain
#print axioms distance
end MIPStar.Connes.Phase3Obstruction.Comet

import Connes.Phase3Obstruction.EmberTotal

/-! Sum the joint pairing with the original lamp estimate.
Track the two tolerances in the nine-step movement estimate. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open Variance (Bridges)
open Steep (Bound)
open Flint (Shift shortSquared lampShort)
open AltPort Crown Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem pathFee (g : Control B δ s) (v₁ : Shift B.shears (3/5*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (hn : n = 5600) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    length B.powers n X ^ 2 + length B.shears n X ^ 2 + disp B.r X ^ 2/2 ≤
      2430*cost B.G X + 410000*tiny s ^ 2 := by
  have u := compactSeries g.a X hx
  rw [total_eq] at u
  have hd := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
    (g.a.order 0).pos) g.hd 2
  have hs : 24*cost B.shears X ≤ 15*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) :=
    Fare.shears ⟨1,B.r,B.t,1⟩ X
  linarith only [Flint.lampShort hn u₁ X hx,Flint.shortSquared hn v₁ X hx,
    sq_nonneg (tiny s),SixGap.split_cost B X,hs,u,hd,
    cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),cost_pos B.G X,sq_nonneg (tiny s)]

theorem distance (g : Control B δ s) (v₁ : Shift B.shears (3/5*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (hn : n = 5600) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm (X - Crown.chain (B.channel n) j X)^2 ≤
      j * (2430 * cost B.G X + 410000 * tiny s ^ 2) := by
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
    linarith only [a,b,c,ih,pathFee g v₁ u₁ hn X hx]

theorem movement (g : Control B δ s) (v₁ : Shift B.shears (3/5*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (hn : n = 5600) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - B.channel n X)^2 ≤ 2430 * cost B.G X + 410000 * tiny s ^ 2 := by
  have a := distance g v₁ u₁ hn X hx 1
  rw [chain_last] at a
  change hsNorm (X-B.channel n X)^2 ≤ (↑(1:ℕ):ℝ) * _ at a
  simpa only [Nat.cast_one,one_mul] using a

#print axioms movement
#print axioms distance
end MIPStar.Connes.Phase3Obstruction.Ember

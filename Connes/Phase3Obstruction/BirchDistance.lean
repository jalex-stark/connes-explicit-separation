import Connes.Phase3Obstruction.BirchGap

/-! The movement estimate for the original nine coordinates.
The refined shear gap and the short central commutators let us pay
for a factor of four on the other side of the squared estimate. -/
namespace MIPStar.Connes.Phase3Obstruction.Birch
open Variance (Bridges)
open Steep (Bound)
open Ray (Regular)
open AltPort Crown Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem pathFee (g : Regular B δ) (hd : 2048*δ ≤ tiny s) (v₁ : Shift B.shears (11/30*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (hn : n = 5600) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    length B.powers n X ^ 2 + length B.shears n X ^ 2 + disp B.r X ^ 2/2 ≤
      1540*cost B.G X + 114000*tiny s ^ 2 := by
  have u := compactSeries g.series X hx
  rw [total_eq] at u
  have hp := g.oa.pos
  have hδ := pow_le_pow_left₀ (show 0 ≤ 2048*δ by positivity) hd 2
  have hs := Ember.shears g hx
  linarith only [Flint.lampShort hn u₁ X hx,shortSquared hn v₁ X hx,
    sq_nonneg (tiny s),SixGap.split_cost B X,hs,u,hδ,sq_nonneg δ,
    cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),cost_pos B.G X,sq_nonneg (tiny s)]

theorem distance (g : Regular B δ) (hd : 2048*δ ≤ tiny s) (v₁ : Shift B.shears (11/30*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (hn : n = 5600) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm (X - Crown.chain (B.channel n) j X)^2 ≤
      j * (1540 * cost B.G X + 114000 * tiny s ^ 2) := by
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
    linarith only [a,b,c,ih,pathFee g hd v₁ u₁ hn X hx]

theorem movement (g : Regular B δ) (hd : 2048*δ ≤ tiny s) (v₁ : Shift B.shears (11/30*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (hn : n = 5600) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - B.channel n X)^2 ≤ 1540 * cost B.G X + 114000 * tiny s ^ 2 := by
  have a := distance g hd v₁ u₁ hn X hx 1
  rw [chain_last] at a
  change hsNorm (X-B.channel n X)^2 ≤ (↑(1:ℕ):ℝ) * _ at a
  simpa only [Nat.cast_one,one_mul] using a

#print axioms movement
#print axioms distance
end MIPStar.Connes.Phase3Obstruction.Birch

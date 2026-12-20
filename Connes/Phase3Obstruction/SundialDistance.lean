import Connes.Phase3Obstruction.SundialTape

/-! Track the actual number of heat steps for the path estimate
of BirchDistance. Use the coarse gap only for this estimate. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Ray (Regular)
open AltPort Crown Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d : ℕ} [NeZero d] {B : Six d} {δ q : ℝ}

theorem pathFee (g : Regular B δ) (hd : 1024*δ ≤ q)
    (gl : Steep.Bound B.powers (5/16*q)) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (k : ℕ) :
    length B.powers (ticks k) X ^ 2 + length B.shears (ticks k) X ^ 2 + disp B.r X ^ 2/2 ≤
      1780*cost B.G X + (60*ticks k+40)*q ^ 2 := by
  have u := compactSeries g.series X hx
  rw [total_eq] at u
  have hp := g.oa.pos
  have hδ := pow_le_pow_left₀ (show 0 ≤ 1024*δ by positivity) hd 2
  have hs := Ember.shears g hx
  have hk : ticks k = 56*k+56*k := by unfold ticks;omega
  have a := Steep.capAt gl X hx (56*k) hk
  have b := capAt (coarse g hd) X hx (56*k) hk
  rw [hk] at a b ⊢
  push_cast at a b ⊢
  linarith only [a,b,SixGap.split_cost B X,hs,u,hδ,sq_nonneg δ,
    cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),cost_pos B.G X,sq_nonneg q,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg q)]

theorem distance (g : Regular B δ) (hd : 1024*δ ≤ q)
    (gl : Steep.Bound B.powers (5/16*q)) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1)
    (ks : List ℕ) :
    hsNorm (X - tape B ks X)^2 ≤
      ks.length * (1780 * cost B.G X + 40 * q ^ 2)+60*(ks.map ticks).sum*q^2 := by
  induction ks with
  | nil =>
    change hsNorm (X-X)^2 ≤ _
    simp [hsNorm_zero]
  | cons k ks ih =>
    rw [last,List.length_cons,List.map_cons,List.sum_cons,Nat.cast_succ,Nat.cast_add]
    let Y := tape B ks X
    have a := distanceHeat B.powers (ticks k) X (rotateMap B.r (heat B.shears (ticks k) Y))
    have b := distanceRotate B.r X (heat B.shears (ticks k) Y)
    have c := distanceHeat B.shears (ticks k) X Y
    rw [Six.channel_eq,Six.half]
    unfold Y at a b c
    linarith only [a,b,c,ih,pathFee g hd gl X hx k]

theorem movement (g : Regular B δ) (hd : 1024*δ ≤ q)
    (gl : Steep.Bound B.powers (5/16*q)) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - B.channel (ticks 46) X)^2 ≤ 1780*cost B.G X + 310000*q^2 := by
  have a := distance g hd gl X hx [46]
  rw [last,show tape B [] X = X from rfl] at a
  apply a.trans
  norm_num [ticks]
  linarith only [sq_nonneg q]

#print axioms movement
#print axioms distance
end MIPStar.Connes.Phase3Obstruction.Sundial

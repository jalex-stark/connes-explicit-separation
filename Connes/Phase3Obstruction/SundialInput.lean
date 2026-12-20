import Connes.Phase3Obstruction.SundialBlocks

/-! Bound the input energy of each heat step by the energy
at the beginning of the current cycle. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Heat Weighted Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d k u : ℕ} [NeZero d] {B : Six d} {q δ : ℝ} {X Y : CMatrix d}

omit [NeZero d] in
theorem input (B : Six d) (X : CMatrix d) :
    cost B.shears X ≤ (23:ℝ)*cost B.G X := by
  have h : 24*cost B.shears X ≤ 15*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) :=
    Fare.shears ⟨1,B.r,B.t,1⟩ X
  linarith only [h,SixGap.split_cost B X,cost_pos B.H X,cost_pos B.G X,sq_nonneg (disp B.r X)]

theorem half (g : Ray.Regular B δ) (hd : 1024*δ ≤ q) (hk : k ≤ 46) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X-B.half (ticks k) X)^2 ≤ 1369*cost B.G X + 550000*q^2 := by
  have c := distanceHeat B.shears (ticks k) X X
  rw [sub_self,hsNorm_zero] at c
  have a := distanceRotate B.r X (heat B.shears (ticks k) X)
  have b := Flint.capAt (fast g hd) X hx (56*k) (show ticks k = 56*k + 56*k by unfold ticks;omega)
  have n := mul_le_mul_of_nonneg_right
    (show (↑(56*k):ℝ) ≤ 2576 by exact_mod_cast (show 56*k ≤ 2576 by omega)) (sq_nonneg q)
  have hp := g.oa.pos
  rw [Six.half]
  linarith only [c,a,b,n,Ember.shears g hx,SixGap.split_cost B X,
    cost_pos B.H X,cost_pos B.G X,cost_pos B.shears X,sq_nonneg (disp B.r X),
    pow_le_pow_left₀ (show 0 ≤ 1024*δ by positivity) hd 2,sq_nonneg q,sq_nonneg δ]

omit [NeZero d] in
theorem shiftPower (B : Six d) (X Y : CMatrix d) :
    cost B.powers Y ≤ 432*cost B.G X + 240*hsNorm (X-Y)^2 := by
  have t (i : Fin 5) : disp (B.H i) Y ^ 2 ≤ 2*disp (B.H i) X ^ 2 + 8*hsNorm (X-Y)^2 := by
    have w := disp_change (B.H i) Y X
    rw [hsNorm_sub_comm Y X] at w
    linarith only [pow_le_pow_left₀ (disp_pos _ _) w 2,sq_nonneg (disp (B.H i) X-2*hsNorm (X-Y))]
  have h := sum_le_sum (s:=univ) (fun i _ => t i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,cost_sum B.H X,Nat.cast_ofNat] at h
  linarith only [h,SixGap.powers_le B Y,SixGap.split_cost B X,sq_nonneg (disp B.r X),
    sq_nonneg (disp B.t X),sq_nonneg (disp B.u X),sq_nonneg (disp B.v X)]

theorem midpoint (g : Ray.Regular B δ) (hd : 1024*δ ≤ q) (hk : k ≤ 46)
    (hx : matrixOpNorm X ≤ 1) (he : Real.sqrt (cost B.G X) ≤ u*q) :
    cost B.powers (B.half (ticks k) X) ≤ 200000000*(u^2+1)*q^2 := by
  linarith only [half g hd hk hx, shiftPower B X (B.half (ticks k) X),
    (Real.sqrt_le_iff.mp he).2,sq_nonneg ((u:ℝ)*q),sq_nonneg q]

#print axioms input
#print axioms midpoint
end MIPStar.Connes.Phase3Obstruction.Sundial

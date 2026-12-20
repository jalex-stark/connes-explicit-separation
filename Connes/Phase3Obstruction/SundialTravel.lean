import Connes.Phase3Obstruction.SundialStart

/-! Split first-cycle travel from the cheaper warm-cycle estimate. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Heat Weighted Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d k : ℕ} [NeZero d] {B : Six d} {q δ : ℝ} {X : CMatrix d}

omit [NeZero d] in
theorem rawPower (B : Six d) (X : CMatrix d) :
    cost B.powers X ≤ 216*cost B.G X := by
  have t := SixGap.powers_le B X
  rw [cost_sum,Nat.cast_ofNat] at t
  linarith only [t,SixGap.split_cost B X,sq_nonneg (disp B.r X),sq_nonneg (disp B.t X),
    sq_nonneg (disp B.u X),sq_nonneg (disp B.v X)]

theorem travel (a : Ray.Regular B δ) (hd : 1024*δ ≤ q) (gl : Steep.Bound B.powers (5/16*q))
    (hk : k ≤ 46) (hx : matrixOpNorm X ≤ 1) (cold : Bool)
    (warm : cold = true ∨ cost B.powers X ≤ 43*(5/16*q)^2) :
    length B.powers (ticks k) (B.half (ticks k) X) ≤
      (if cold then 137 else 37) * Real.sqrt (cost B.G X) + 900*q := by
  have hp : 0 ≤ q := by linarith only [hd,a.oa.pos]
  have u := Steep.capAt gl X hx (56*k) (show ticks k = 56*k + 56*k by unfold ticks;omega)
  have n := mul_le_mul_of_nonneg_right
    (show (↑(56*k):ℝ) ≤ 2576 by exact_mod_cast (show 56*k ≤ 2576 by omega)) (sq_nonneg q)
  have b : hsNorm (X-B.half (ticks k) X) ≤ 37*Real.sqrt (cost B.G X) + 742*q := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [half a hd hk hx,Real.sq_sqrt (cost_pos B.G X),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) hp,sq_nonneg q]
  apply (Heat.move B.powers (ticks k) (B.half (ticks k) X) X).trans
  cases cold
  · have m : length B.powers (ticks k) X ≤ 148*q := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [u,n,warm.resolve_left (by decide),sq_nonneg q]
    simp only [Bool.false_eq_true,↓reduceIte]
    linarith only [b,m,hp]
  · have m : length B.powers (ticks k) X ≤ 100*Real.sqrt (cost B.G X)+148*q := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [u,n,rawPower B X,Real.sq_sqrt (cost_pos B.G X),cost_pos B.G X,
        mul_nonneg (Real.sqrt_nonneg (cost B.G X)) hp,sq_nonneg q]
    simp only [↓reduceIte]
    linarith only [b,m,hp]

#print axioms travel
end MIPStar.Connes.Phase3Obstruction.Sundial

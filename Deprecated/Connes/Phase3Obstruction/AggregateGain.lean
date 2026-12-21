import Deprecated.Connes.Phase3Obstruction.AggregateMeter

/-! Apply the bound on the sum of the four lengths before
multiplying by the common reach. -/
namespace MIPStar.Connes.Phase3Obstruction.Aggregate
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

theorem Metered.cross (c : Metered B n q Z) (i : Fin 4) :
    let Y := Weighted.block B n Z
    let R := 111*Real.sqrt (cost B.G Z)+400000*q
    disp (B.G (Fin.natAdd 5 i)) Y^2 ≤ (2776*q)^2 + 2*(2776*q)*R +
      2*R*length B.powers n (act (out B i) Y) := by
  have u := c.toGainInputs.atMid i
  have b := c.reach
  have p := c.pos
  have t := mul_le_mul u b (length_pos _ _ _) (by positivity)
  have y := mul_le_mul_of_nonneg_right b
    (length_pos B.powers n (act (out B i) (Weighted.block B n Z)))
  have g := oneSided (B.G (Fin.natAdd 5 i)) (X:=mid B n Z) (n:=n) (U:=B.powers)
  dsimp only
  unfold Hinge.out at y ⊢
  rw [Weighted.block,Module.End.mul_apply] at y ⊢
  linarith only [g,t,y,pow_le_pow_left₀ (disp_pos _ _) u 2]

theorem Metered.gain (c : Metered B n q Z) :
    cost B.G (Weighted.block B n Z) ≤
      571000*Real.sqrt (cost B.G Z)*q + 2^32*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) c.toGainInputs.atEnd 2
  rw [speed_sq,totalFive] at a
  have p := c.pos
  have w := mul_le_mul_of_nonneg_left c.lengths
    (show 0 ≤ 111*Real.sqrt (cost B.G Z)+400000*q by positivity)
  have u := add_le_add (c.cross 0)
    (add_le_add (c.cross 1) (add_le_add (c.cross 2) (c.cross 3)))
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  have m (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m] at t
  simp only [first,Nat.cast_ofNat] at t
  dsimp only [Y] at t
  linarith only [t,a,u,w,sq_nonneg q,mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) c.pos]

#print axioms Metered.gain
end MIPStar.Connes.Phase3Obstruction.Aggregate

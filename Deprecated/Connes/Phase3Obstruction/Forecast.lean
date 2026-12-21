import Deprecated.Connes.Phase3Obstruction.Cruise

/-! Combine the shifted lengths with the one-sided heat pairing. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 640000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

theorem GainInputs.cross (c : GainInputs B n q Z) (i : Fin 4) {L : ℝ} (hl : L ≤ 58300)
    (w : length B.powers n (act (out B i) (Weighted.block B n Z)) ≤ L*q) :
    disp (B.G (Fin.natAdd 5 i)) (Weighted.block B n Z)^2 ≤
      (296*(L+1242))*Real.sqrt (cost B.G Z)*q + 18000000000*q^2 := by
  have u := c.atMid i
  have b := c.reach
  have p := c.pos
  have t := mul_le_mul u b (length_pos _ _ _) (by positivity)
  have y := mul_le_mul b w (length_pos _ _ _) (by positivity)
  have g := oneSided (B.G (Fin.natAdd 5 i)) (X:=mid B n Z) (n:=n) (U:=B.powers)
  unfold Hinge.out at y
  rw [Weighted.block,Module.End.mul_apply] at y ⊢
  linarith only [g,t,y,pow_le_pow_left₀ (disp_pos _ _) u 2,sq_nonneg q,
    mul_le_mul_of_nonneg_right hl (sq_nonneg q)]

theorem GainInputs.gain (c : GainInputs B n q Z) :
    cost B.G (Weighted.block B n Z) ≤
      1730000*Real.sqrt (cost B.G Z)*q + 2^32*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) c.atEnd 2
  rw [speed_sq,totalFive] at a
  obtain ⟨x,y,z⟩ := c.lengths
  have u := add_le_add (c.cross 0 (by norm_num) x)
    (add_le_add (c.cross 1 (by norm_num) y)
      (add_le_add (c.cross 2 le_rfl (z 2)) (c.cross 3 le_rfl (z 3))))
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  have m (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m] at t
  simp only [first,Nat.cast_ofNat] at t
  dsimp only [Y] at t
  linarith only [t,a,u,sq_nonneg q,mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) c.pos]

#print axioms GainInputs.gain
end MIPStar.Connes.Phase3Obstruction

import Connes.Phase3Obstruction.TangentLength

/-! Apply the bound on the sum of the four lengths before
multiplying by the common reach. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a b u R : ℝ}

theorem Metered.cross (c : Metered B n q a b u Z) (hr : length B.powers n (mid B n Z) ≤ R) (i : Fin 4) {V : ℝ}
    (j : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ V) :
    let Y := Weighted.block B n Z
    disp (B.G (Fin.natAdd 5 i)) Y^2 ≤ (3856*q)^2 + 2*V*R +
      2*R*length B.powers n (act (out B i) Y) := by
  have v := c.base.toGainInputs.atMid i
  have p := c.base.pos
  have l := c.left
  have t := mul_le_mul j hr (length_pos _ _ _) ((disp_pos _ _).trans j)
  have y := mul_le_mul_of_nonneg_right hr
    (length_pos B.powers n (act (out B i) (Weighted.block B n Z)))
  have g := oneSided (B.G (Fin.natAdd 5 i)) (X:=mid B n Z) (n:=n) (U:=B.powers)
  dsimp only
  unfold Hinge.out at y ⊢
  rw [Weighted.block,Module.End.mul_apply] at y ⊢
  linarith only [g,t,y,pow_le_pow_left₀ (disp_pos _ _) v 2]

theorem Metered.gain (c : Metered B n q a b u Z) (hr : length B.powers n (mid B n Z) ≤ R) :
    cost B.G (Weighted.block B n Z) ≤
      9800/9*R*q + 1700000*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) c.base.toGainInputs.atEnd 2
  rw [speed_sq,totalFive] at a
  have p := c.base.pos
  have w := mul_le_mul_of_nonneg_left c.lengths
    ((length_pos _ _ _).trans hr)
  have rot : disp (B.G (Fin.natAdd 5 (0:Fin 4))) (mid B n Z) ≤ 16*q := by
    rw [show 16*q = 2*(8*q) by ring]
    exact c.other.2
  have h (i) := c.cross hr i (c.atMid i)
  have u := add_le_add (c.cross hr 0 rot)
    (add_le_add (h 1) (add_le_add (h 2) (h 3)))
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  have m (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m] at t
  simp only [first,Nat.cast_ofNat] at t
  dsimp only [Y] at t
  linarith only [t,a,u,w,sq_nonneg q]

#print axioms Metered.gain
end MIPStar.Connes.Phase3Obstruction.Tangent

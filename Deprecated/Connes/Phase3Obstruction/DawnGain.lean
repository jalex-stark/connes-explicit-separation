import Deprecated.Connes.Phase3Obstruction.DawnLength

/-! Adapt FareGain and PrismReach to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Step
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a b u R : ℝ}

theorem gain (c : Step.Metered B n q a b u Z) (hr : length B.powers n (mid B n Z) ≤ R) :
    cost B.G (Weighted.block B n Z) ≤
      9400/9*R*q + 1700000*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) c.base.toGainInputs.atEnd 2
  rw [speed_sq,totalFive] at a
  have p := c.base.pos
  have w := mul_le_mul_of_nonneg_left (lengths c)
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

#print axioms gain
end MIPStar.Connes.Phase3Obstruction.Dawn.Step

namespace MIPStar.Connes.Phase3Obstruction.Dawn.Energy
open Prism (energy)
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
variable {d n k q e u w : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d}
variable {a b c h v t : ℝ}


theorem gain {w R : ℝ} (g : Step.Metered B n w a b c Z)
    (l : length B.powers n (mid B n Z) ≤ R) :
    energy B (Weighted.block B n Z) ≤ 9400/9*R*w + 2000000*w^2 := by
  have m := pow_le_pow_left₀ (speed_pos _ _) g.base.toGainInputs.atEnd 2
  rw [speed_sq,total_eq] at m
  unfold energy
  linarith only [Step.gain g l,m,sq_nonneg w]


end MIPStar.Connes.Phase3Obstruction.Dawn.Energy

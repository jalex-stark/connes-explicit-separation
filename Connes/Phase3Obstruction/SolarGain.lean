import Connes.Phase3Obstruction.SolarTransport

/-! Pair all four signed differences against the same average and apply Cauchy once. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Step
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a b u R : ℝ}

theorem Metered.cross (c : Metered B n q a b u Z) (hr : length B.powers n (mid B n Z) ≤ R)
    (i : Fin 4) {V : ℝ} (j : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ V) :
    let Y := Weighted.block B n Z
    disp (B.G (Fin.natAdd 5 i)) Y^2 ≤ (1501*q)^2 + 2*V*R +
      2*(metric d).dot (mid B n Z-Y) (act (B.G (Fin.natAdd 5 i))⁻¹ Y) := by
  have v := c.base.toGainInputs.atMid i
  have t := mul_le_mul j hr (length_pos _ _ _) ((disp_pos _ _).trans j)
  have g := Comet.retain (B.G (Fin.natAdd 5 i)) (X:=mid B n Z) (n:=n) (U:=B.powers)
  dsimp only
  rw [Weighted.block,Module.End.mul_apply]
  linarith only [g,t,pow_le_pow_left₀ (disp_pos _ _) v 2]

theorem paired (c : Metered B n q a b u Z) (hr : length B.powers n (mid B n Z) ≤ R) :
    let Y := Weighted.block B n Z
    4*(metric d).dot (mid B n Z-Y) (blend B Y) +
      R*(3*(1683/2*a+16*q)+16*q) ≤ 4680*R*q := by
  intro Y
  have f := Heat.cs B.powers n (mid B n Z) (blend B Y)
  change (metric d).dot (mid B n Z-Y) (blend B Y) ≤ _ at f
  have w := mul_le_mul_of_nonneg_left c.lengths ((length_pos _ _ _).trans hr)
  have t := mul_le_mul_of_nonneg_right hr (length_pos B.powers n (blend B Y))
  dsimp only [Y] at f t w ⊢
  linarith only [f,t,w]

theorem gain (c : Step.Metered B n q a b u Z) (hr : length B.powers n (mid B n Z) ≤ R) :
    cost B.G (Weighted.block B n Z) ≤
      260*R*q + 251300*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) c.base.toGainInputs.atEnd 2
  rw [speed_sq,totalFive] at a
  have p := c.base.pos
  have w := paired c hr
  let f (i : Fin 4) := B.G (Fin.natAdd 5 i)
  have eq : blend B Y = (1/4:ℝ) • ((act (f 0)⁻¹ Y + act (f 1)⁻¹ Y) +
      (act (f 2)⁻¹ Y + act (f 3)⁻¹ Y)) := rfl
  dsimp only at w
  rw [eq,Form.scale',Form.add',Form.add',Form.add'] at w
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
  dsimp only [f,Y] at w
  linarith only [t,a,u,w,sq_nonneg q]

#print axioms gain
end MIPStar.Connes.Phase3Obstruction.Solar.Step

namespace MIPStar.Connes.Phase3Obstruction.Solar.Energy
open Prism (energy)
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
variable {d n k q e u w : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d}
variable {a b c h v t : ℝ}


theorem gain {w R : ℝ} (g : Step.Metered B n w a b c Z)
    (l : length B.powers n (mid B n Z) ≤ R) :
    energy B (Weighted.block B n Z) ≤ 260*R*w + 253000*w^2 := by
  have m := pow_le_pow_left₀ (speed_pos _ _) g.base.toGainInputs.atEnd 2
  rw [speed_sq,total_eq] at m
  unfold energy
  linarith only [Step.gain g l,m,sq_nonneg w]


end MIPStar.Connes.Phase3Obstruction.Solar.Energy

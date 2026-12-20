import Connes.Phase3Obstruction.SolarInput

/-! Bound the length of the averaged translate via one quadratic estimate on the whole reserve. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Step
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1080000
set_option maxRecDepth 15000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a b u : ℝ}

namespace Metered
variable (c : Metered B n q a b u Z)
include c

theorem atMid (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 1683/2*a+16*q := by
  rw [show 1683/2*a+16*q = 17/6*(27*(11*a))+2*(8*q) by ring]
  fin_cases i
  · exact c.other.1.1
  · exact c.other.1.2.1
  · exact c.other.1.2.2.1
  · exact c.other.1.2.2.2

theorem atEnd : speed B.H (Weighted.block B n Z) ≤ 32*b := by
  have p := c.base.pos
  have pb := c.right
  have pu := c.extra
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq]
  have t : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 24/5*b := c.lamp
  linarith only [quadLamps B.sum_pow (Weighted.block B n Z),cost_upper t,sq_nonneg b]


theorem lengths :
    let Y := Weighted.block B n Z
    4*length B.powers n (blend B Y) + (3*(1683/2*a+16*q)+16*q) ≤ 4680*q := by
  intro Y
  have p := c.base.pos
  have pu := c.extra
  have h₁ : 0 ≤ Y := (sound_block B n).pos c.base.hp
  have h₂ : Y ≤ 1 := (sound_block B n).le_one c.base.hu
  have h₃ : 4*speed B.H (blend B Y) ≤ 15*(32*b)+47*(3*u) :=
    (averaged c.tests c.base.self (by positivity)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left c.atEnd (by norm_num)) _)
  have v := pow_le_pow_left₀ (mul_nonneg (by norm_num) (speed_pos _ _)) h₃ 2
  have m : 0 ≤ ∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) Y :=
    sum_nonneg fun _ _ => Slots.slotPositive B n _ h₁
  have cap : a^2+b^2+u^2+49/16*(∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) Y) ≤ q^2 := c.cap
  let J := 4*length B.powers n (blend B Y)
  have j : J^2 ≤ 14930000*(q^2-a^2) := by
    unfold J
    linarith only [v,m,cap,orderCost h₁ h₂ c.check,movedForm c.base.steps h₁ h₂ B,
      sq_nonneg (14*b-33*u),sq_nonneg b,sq_nonneg u]
  have g : J + 5049/2*a ≤ 4616*q := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [j,sq_nonneg (5049/2*J-14930000*a),sq_nonneg q]
  change J + _ ≤ _
  linarith only [g]

end Metered
#print axioms Metered.lengths
end MIPStar.Connes.Phase3Obstruction.Solar.Step

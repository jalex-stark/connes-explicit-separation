import Connes.Phase3Obstruction.TangentInput

/-! Add the four translated lengths using a shared bound on the sum
of the squared charges. The shear part of the same budget controls
the four initial displacements. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1080000
set_option maxRecDepth 15000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a b u : ℝ}

namespace Metered
variable (c : Metered B n q a b u Z)
include c

theorem atMid (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 2176*a+16*q := by
  rw [show 2176*a+16*q = 17/6*(32*(24*a))+2*(8*q) by ring]
  fin_cases i
  · exact c.other.1.1
  · exact c.other.1.2.1
  · exact c.other.1.2.2.1
  · exact c.other.1.2.2.2

theorem atEnd : speed B.H (Weighted.block B n Z) ≤ 76*b := by
  have p := c.base.pos
  have pb := c.right
  have pu := c.extra
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq]
  have t : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 23/2*b := c.lamp
  linarith only [quadLamps B.sum_pow (Weighted.block B n Z),cost_upper t,sq_nonneg b]

theorem lengths :
    let Y := Weighted.block B n Z
    let l := fun (i : Fin 4) => length B.powers n (act (out B i) Y)
    l 0 + (l 1 + (l 2 + l 3)) + (3*(2176*a+16*q)+16*q) ≤ 19600*q := by
  intro Y l
  have p := c.base.pos
  have pb := c.right
  have pu := c.extra
  have h₀ : Compared B Y (3*u) := by
    have a : act (1 : UnitaryMatrix d) Y = Y := by
      change (1 : CMatrix d)*Y*star (1 : CMatrix d) = Y
      simp
    have m : Compared B (act 1 Y) (3*u) := Accel.from_suffix c.tests c.base.self 0
    rwa [a] at m
  have s : speed B.H Y ≤ 76*b := c.atEnd
  let m := fun (i : Fin 4) => Aggregate.slotPrice B n (.inr (.inl i)) Y
  have cap : a^2+b^2+u^2+4/25*(m 0+(m 1+(m 2+m 3))) ≤ q^2 := by
    have h := c.cap
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero] at h
    exact h
  have w (i : Fin 4) (v : ℝ) (t : speed B.H (act (out B i) Y) ≤ v) :
      l i ^ 2 ≤ 60*(96/100*v^2+22000*(3*u)^2) + 10649844*m i := by
    have j := pow_le_pow_left₀ (speed_pos _ _) t 2
    rw [speed_sq] at j
    have vp := (sound_block B n).pos c.base.hp
    have vu := (sound_block B n).le_one c.base.hu
    have x := Tangent.movedForm c.base.steps vp vu B i
    have y := c.orders.powers vp vu (some i)
    change cost B.powers (act (out B i) Y) ≤ 96/100*totalFive B.H (act (out B i) Y) + _ at y
    dsimp only [l,m,Y] at j y ⊢
    linarith only [x,y,j]
  have hp : 0 ≤ 3*u := by positivity
  have z := w 0 (76*b+30*u) ((Hinge.rotate h₀ hp).trans (by linarith only [s]))
  have t := w 1 (616*b+15*u) ((Aggregate.tilt h₀ hp).trans (by linarith only [s,pb]))
  have h (i) := w i (616*b+288*u)
    ((Aggregate.spinBound c.tests c.base.self hp i).trans (by linarith only [s,pb]))
  have pm (i) : 0 ≤ m i := Aggregate.slotPositive B n _ ((sound_block B n).pos c.base.hp)
  let L := l 0+(l 1+(l 2+l 3))
  have k : L^2 ≤ 335000000*(q^2-a^2) := by
    unfold L
    linarith only [cap,z,t,h 2,h 3,pm 0,pm 1,pm 2,pm 3,sq_nonneg (4*b-5*u),sq_nonneg u,sq_nonneg b,
      sq_nonneg (l 0-l 1),sq_nonneg (l 2-l 3),sq_nonneg (l 0+l 1-l 2-l 3)]
  have v : L+6528*a ≤ 19536*q := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [k,sq_nonneg (6528*L-335000000*a),sq_nonneg q]
  change L + _ ≤ _
  linarith only [v]

end Metered
#print axioms Metered.lengths
end MIPStar.Connes.Phase3Obstruction.Tangent

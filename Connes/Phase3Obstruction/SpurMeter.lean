import Connes.Phase3Obstruction.SpurShear

/-! With order checks at the current point and translated starts,
the fixed-origin and shifted power costs both use the shorter series. -/
namespace MIPStar.Connes.Phase3Obstruction.Spur
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

structure GainInputs (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop where
  pos : 0 ≤ q
  lamp : Brisk.Lamp.Pace B.powers n (8*q) Z
  root : Shear.Pace B.shears n (24*q) Z
  mid_cost : Brisk.Lamp.Pace B.powers n q (mid B n Z)
  other : B.Other (mid B n Z) (5*(32*(24*q))+2*(8*q))
  tests : Passed (Weighted.block B n Z) (3*q) (propagation B)
  start : Passed Z (8*q) (targetTest B)
  self : IsSelfAdjoint (Weighted.block B n Z)
  init : IsSelfAdjoint Z

namespace GainInputs
variable (c : GainInputs B n q Z)
include c

omit c in
theorem midpoint :
    hsNorm (Z-mid B n Z)^2 ≤ length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 := by
  have b := distanceRotate B.r Z (heat B.shears n Z)
  have t := distanceHeat B.shears n Z Z
  rw [sub_self,hsNorm_zero] at t
  rw [mid,Module.End.mul_apply]
  linarith only [b,t]

theorem atMid (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 3856*q := by
  rw [show (3856:ℝ)*q = 5*(32*(24*q))+2*(8*q) by ring]
  fin_cases i
  · exact c.other.1
  · exact c.other.2.1
  · exact c.other.2.2.1
  · exact c.other.2.2.2

theorem atEnd : speed B.H (Weighted.block B n Z) ≤ 178*q := by
  have p := c.pos
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq]
  have t : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 27*q := c.mid_cost.close
  linarith only [quadLamps B.sum_pow (Weighted.block B n Z),cost_upper t,sq_nonneg q]

end GainInputs

structure Metered (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop extends GainInputs B n q Z where
  active : Orders B (3*q) Z
  future : Orders B (3*q) (Weighted.block B n Z)
  hp : 0 ≤ Z
  hu : Z ≤ 1
  steps : n = 50000
  moves : (∑ i : Fin 4, Aggregate.slotPrice B n (.inr (.inl i)) (Weighted.block B n Z)) ≤ 25/4*q^2

namespace Metered
variable (c : Metered B n q Z)
include c

theorem pair :
    length B.powers n Z ^ 2 + length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 ≤
      2601 * cost B.G Z + 47000000000*q^2 := by
  have h : act (1 : UnitaryMatrix d) Z = Z := by
    change (1:CMatrix d)*Z*star (1:CMatrix d) = Z
    simp
  have z := c.active.powers c.hp c.hu none
  change cost B.powers (act 1 Z) ≤ 96/100*totalFive B.H (act 1 Z) + 22000*(3*q)^2 at z
  rw [h,total_eq] at z
  linarith only [z,c.lamp.travel,c.root.travel,B.split_cost Z,Oriented.smallShears B Z,cost_pos B.shears Z,
    cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg q]

theorem movement :
    hsNorm (Z - Weighted.block B n Z) ≤ 51*Real.sqrt (cost B.G Z) + 219000*q := by
  have p := c.pos
  have a := distanceHeat B.powers n Z (mid B n Z)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [Weighted.block,Module.End.mul_apply]
  linarith only [a,GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),c.pair,sq_nonneg q,cost_pos B.G Z,
    Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

theorem reach :
    length B.powers n (mid B n Z) ≤ 69*Real.sqrt (cost B.G Z) + 294000*q := by
  have p := c.pos
  apply (Heat.move B.powers n (mid B n Z) Z).trans
  apply (sq_le_sq₀ (add_nonneg (length_pos _ _ _) (hsNorm_nonneg _)) (by positivity)).mp
  have h : act (1 : UnitaryMatrix d) Z = Z := by
    change (1:CMatrix d)*Z*star (1:CMatrix d) = Z
    simp
  have z := c.active.powers c.hp c.hu none
  change cost B.powers (act 1 Z) ≤ 96/100*totalFive B.H (act 1 Z) + 22000*(3*q)^2 at z
  rw [h,total_eq] at z
  linarith only [GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),sq_nonneg q,
    sq_nonneg (5*length B.powers n Z - 4*hsNorm (Z-mid B n Z)),
    z,c.lamp.travel,c.root.travel,B.split_cost Z,Oriented.smallShears B Z,
    cost_pos B.H Z,cost_pos B.shears Z,sq_nonneg (disp B.r Z),
    cost_pos B.G Z,Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

theorem lengths :
    let Y := Weighted.block B n Z
    let l := fun (i : Fin 4) => length B.powers n (act (out B i) Y)
    l 0 + (l 1 + (l 2 + l 3)) ≤ 59490*q := by
  intro Y l
  have p := c.pos
  have h₀ : Compared B Y (3*q) := by
    have a : act (1 : UnitaryMatrix d) Y = Y := by
      change (1 : CMatrix d)*Y*star (1 : CMatrix d) = Y
      simp
    have m : Compared B (act 1 Y) (3*q) := Accel.from_suffix c.tests c.self 0
    rwa [a] at m
  have a : speed B.H Y ≤ 178*q := c.toGainInputs.atEnd
  let m := fun (i : Fin 4) => Aggregate.slotPrice B n (.inr (.inl i)) Y
  have b : m 0 + (m 1 + (m 2 + m 3)) ≤ 25/4*q^2 := by
    have h := c.moves
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero] at h
    exact h
  have w (i : Fin 4) (u : ℝ) (t : speed B.H (act (out B i) Y) ≤ u*q) :
      l i ^ 2 ≤ 60*(96/100*u^2+22000*3^2)*q^2 + 58805504*m i := by
    have j := pow_le_pow_left₀ (speed_pos _ _) t 2
    rw [speed_sq] at j
    have vp := (sound_block B n).pos c.hp
    have vu := (sound_block B n).le_one c.hu
    have x := Brisk.movedForm c.steps vp vu B i
    have y := c.future.powers vp vu (some i)
    change cost B.powers (act (out B i) Y) ≤ 96/100*totalFive B.H (act (out B i) Y) + _ at y
    dsimp only [l,m,Y] at j y ⊢
    linarith only [x,y,j]
  have hp : 0 ≤ 3*q := by positivity
  have z := w 0 208 ((Hinge.rotate h₀ hp).trans (by linarith only [a]))
  have t := w 1 1457 ((Aggregate.tilt h₀ hp).trans (by linarith only [a,p]))
  have h (i) := w i 1730 ((Aggregate.spinBound c.tests c.self hp i).trans (by linarith only [a,p]))
  have k : (l 0+(l 1+(l 2+l 3)))^2 ≤ (59490*q)^2 := by
    linarith only [b,z,t,h 2,h 3,sq_nonneg q,
      sq_nonneg (l 0-l 1),sq_nonneg (l 2-l 3),sq_nonneg (l 0+l 1-l 2-l 3)]
  exact le_of_sq_le_sq k (by positivity)

end Metered

#print axioms Metered.reach
#print axioms Metered.lengths
end MIPStar.Connes.Phase3Obstruction.Spur

import Deprecated.Connes.Phase3Obstruction.LocalRadius
import Deprecated.Connes.Phase3Obstruction.Pump

/-!
Use the fixed-origin estimates at every weighted cycle.
Periodicity is only needed at the starting point. The lamp and
shear errors are bounded by the separate Hinge contracts there.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted FiveSharp Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
variable {d n h : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

theorem cycleCharge [NeZero h] {U : Fin h → UnitaryMatrix d} (c : Contract U n q Z) :
    length U n Z ^ 2 ≤ 234 * cost U Z + 2800000000*q^2 := by
  linarith only [pow_le_pow_left₀ (length_pos _ _ _) c.travel 2,
    Real.sq_sqrt (cost_pos U Z),sq_nonneg (3*Real.sqrt (cost U Z)-51200*q),sq_nonneg q]

theorem localMove (c : Cycle B n q Z) (h : Passed Z (8*q) (targetTest B))
    (hx : IsSelfAdjoint Z) :
    hsNorm (Z - Weighted.block B n Z) ≤ 130*Real.sqrt (cost B.G Z) + 100000*q := by
  have p := c.pos
  have a := distanceHeat B.powers n Z (rotateMap B.r (heat B.shears n Z))
  have b := distanceRotate B.r Z (heat B.shears n Z)
  have t := distanceHeat B.shears n Z Z
  rw [sub_self,hsNorm_zero] at t
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [Weighted.block,mid,Module.End.mul_apply,Module.End.mul_apply]
  linarith only [a,b,t,cycleCharge c.lamp,cycleCharge c.root,localPower h hx,B.split_cost Z,
    B.shears_le Z,cost_pos B.shears Z,cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg q,
    cost_pos B.G Z,Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

theorem localReach (c : Cycle B n q Z) (h : Passed Z (8*q) (targetTest B))
    (hx : IsSelfAdjoint Z) :
    length B.powers n (mid B n Z) ≤ 162*Real.sqrt (cost B.G Z) + 21000*q := by
  have p := c.pos
  have ht : Real.sqrt (cost B.powers Z) + Real.sqrt (cost B.shears Z) ≤
      52/5*Real.sqrt (cost B.G Z) + 33*q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [localPower h hx,B.split_cost Z,B.shears_le Z,
      sq_nonneg (Real.sqrt (cost B.powers Z) - 2*Real.sqrt (cost B.shears Z)),
      Real.sq_sqrt (cost_pos B.powers Z),Real.sq_sqrt (cost_pos B.shears Z),
      Real.sq_sqrt (cost_pos B.G Z),cost_pos B.G Z,sq_nonneg q,
      mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]
  have z : disp B.r Z ≤ 6*Real.sqrt (cost B.G Z) :=
    disp_le_sqrt B.G Z 5 (k:=6) (by norm_num) (by norm_num)
  have r : hsNorm (Z-mid B n Z) ≤ disp B.r Z + length B.shears n Z :=
    (rotate_dist _ _ _).trans (add_le_add le_rfl (dist _ _ _))
  apply (Heat.move B.powers n (mid B n Z) Z).trans
  linarith only [ht,z,r,c.lamp.travel,c.root.travel,p]

theorem localCross (c : Cycle B n q Z) (h : Passed Z (8*q) (targetTest B))
    (hx : IsSelfAdjoint Z) (i : Fin 4) :
    disp (B.G (Fin.natAdd 5 i)) (Weighted.block B n Z)^2 ≤
      34100000*Real.sqrt (cost B.G Z)*q + 4500000000*q^2 := by
  have u := c.start i
  have b := localReach c h hx
  have w := c.shifted i
  have p := c.pos
  have t := mul_le_mul u b (length_pos _ _ _) (by positivity)
  have y := mul_le_mul b w (add_nonneg (length_pos _ _ _) (length_pos _ _ _)) (by positivity)
  have g := polar (B.G (Fin.natAdd 5 i)) (X:=mid B n Z) (n:=n) (U:=B.powers)
  unfold Hinge.out at y
  rw [Weighted.block,Module.End.mul_apply] at y ⊢
  linarith only [g,t,y,pow_le_pow_left₀ (disp_pos _ _) u 2,sq_nonneg q,
    mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

theorem localGain (c : Cycle B n q Z) (h : Passed Z (8*q) (targetTest B))
    (hx : IsSelfAdjoint Z) :
    cost B.G (Weighted.block B n Z) ≤
      3800000*Real.sqrt (cost B.G Z)*q + 2^29*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) (speed_after c.pos c.after) 2
  rw [speed_sq,totalFive] at a
  have u := sum_le_sum (s:=univ) (fun i _ => localCross c h hx i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at u
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  simp only [first,Nat.cast_ofNat] at t
  dsimp only [Y] at t
  linarith only [t,a,u,sq_nonneg q,mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) c.pos]

#print axioms localGain
#print axioms localMove
end MIPStar.Connes.Phase3Obstruction

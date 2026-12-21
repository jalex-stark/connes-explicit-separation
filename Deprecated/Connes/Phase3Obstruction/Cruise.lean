import Deprecated.Connes.Phase3Obstruction.GainInputs

/-!
Apply the fixed-origin inequality to the initial two paths and also
to their composition. The squared estimates give some slack even
when both paths have relatively loose budgets.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 640000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

namespace GainInputs
variable (c : GainInputs B n q Z)
include c

theorem midpoint :
    hsNorm (Z-mid B n Z)^2 ≤ length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 := by
  have b := distanceRotate B.r Z (heat B.shears n Z)
  have t := distanceHeat B.shears n Z Z
  rw [sub_self,hsNorm_zero] at t
  rw [mid,Module.End.mul_apply]
  linarith only [b,t]

theorem movement :
    hsNorm (Z - Weighted.block B n Z) ≤ 121*Real.sqrt (cost B.G Z) + 103000*q := by
  have p := c.pos
  have a := distanceHeat B.powers n Z (mid B n Z)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [Weighted.block,Module.End.mul_apply]
  linarith only [a,c.midpoint,c.lamp.travel,c.root.travel,localPower c.start c.init,B.split_cost Z,
    B.shears_le Z,cost_pos B.shears Z,cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg q,
    cost_pos B.G Z,Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

theorem reach :
    length B.powers n (mid B n Z) ≤ 148*Real.sqrt (cost B.G Z) + 147000*q := by
  have p := c.pos
  apply (Heat.move B.powers n (mid B n Z) Z).trans
  apply (sq_le_sq₀ (add_nonneg (length_pos _ _ _) (hsNorm_nonneg _)) (by positivity)).mp
  linarith only [c.lamp.travel,c.root.travel,c.midpoint,localPower c.start c.init,B.split_cost Z,
    B.shears_le Z,cost_pos B.shears Z,cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg q,
    sq_nonneg (length B.powers n Z - 2*hsNorm (Z-mid B n Z)),
    cost_pos B.G Z,Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

theorem atMid (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 1242*q := by
  rw [show (1242:ℝ)*q = 9*(23*(6*q)) by ring]
  fin_cases i
  · exact c.other.1
  · exact c.other.2.1
  · exact c.other.2.2.1
  · exact c.other.2.2.2

theorem atEnd : speed B.H (Weighted.block B n Z) ≤ 152*q := by
  have p := c.pos
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq]
  have t : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 23*q := c.mid_cost.close
  linarith only [quadLamps B.sum_pow (Weighted.block B n Z),cost_upper t,sq_nonneg q]

theorem lengths :
    let Y := Weighted.block B n Z
    let l := fun (i : Fin 4) => length B.powers n (act (out B i) Y)
    l 0 ≤ 31300*q ∧ l 1 ≤ 56800*q ∧ ∀ i, l i ≤ 58300*q := by
  let Y := Weighted.block B n Z
  have p := c.pos
  have h₀ : Compared B Y (q/2) := by
    have l : act (1 : UnitaryMatrix d) Y = Y := by
      change (1 : CMatrix d)*Y*star (1 : CMatrix d) = Y
      simp
    have m : Compared B (act 1 Y) (q/2) := Accel.from_suffix c.tests c.self 0
    rwa [l] at m
  have a : speed B.H Y ≤ 152*q := c.atEnd
  have w (i : Fin 4) {v u : ℝ} (hv : 0 ≤ v)
      (hu : 202*6*u^2 + 104857600*3^2 ≤ v^2)
      (t : speed B.H (act (out B i) Y) ≤ u*q) :
      length B.powers n (act (out B i) Y) ≤ v*q := by
    apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
    have m := pow_le_pow_left₀ (speed_pos _ _) t 2
    rw [speed_sq,totalFive] at m
    have x := (c.moved_cost i).travel
    unfold Y at m ⊢
    linarith only [B.powers_le (act (out B i) (Weighted.block B n Z)),m,x,
      mul_le_mul_of_nonneg_right hu (sq_nonneg q)]
  refine ⟨w 0 (u:=157) (by norm_num) (by norm_num) ?_,
    w 1 (u:=1371) (by norm_num) (by norm_num) ?_,?_⟩
  · exact (Hinge.rotate h₀ (by positivity)).trans (by linarith only [a])
  · exact (Hinge.shear h₀ (by positivity)).trans (by linarith only [a,p])
  · intro i
    apply w i (u:=1421) (by norm_num) (by norm_num)
    exact (spin c.tests c.self (by positivity) i).trans (by linarith only [c.atEnd,p])

#print axioms movement
#print axioms reach
#print axioms lengths
end GainInputs
end MIPStar.Connes.Phase3Obstruction

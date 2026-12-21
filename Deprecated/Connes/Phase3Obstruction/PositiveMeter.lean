import Deprecated.Connes.Phase3Obstruction.PositiveQuotas

/-! With order checks at the current point and translated starts,
the fixed-origin and shifted power costs both use the shorter series. -/
namespace MIPStar.Connes.Phase3Obstruction.Positive
open AltPort Crown Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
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

theorem atMid (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 3726*q := by
  rw [show (3726:ℝ)*q = 9*(23*(18*q)) by ring]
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

end GainInputs

structure Metered (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop extends GainInputs B n q Z where
  active : Orders B q Z
  future : Orders B q (Weighted.block B n Z)
  hp : 0 ≤ Z
  hu : Z ≤ 1

namespace Metered
variable (c : Metered B n q Z)
include c

theorem pair :
    length B.powers n Z ^ 2 + length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 ≤
      7272 * cost B.G Z + 41000000000*q^2 := by
  have h : act (1 : UnitaryMatrix d) Z = Z := by
    change (1:CMatrix d)*Z*star (1:CMatrix d) = Z
    simp
  have z := c.active.powers c.hp c.hu none
  change cost B.powers (act 1 Z) ≤ 96/100*totalFive B.H (act 1 Z) + 22000*q^2 at z
  rw [h,total_eq] at z
  linarith only [z,c.lamp.travel,c.root.travel,B.split_cost Z,B.shears_le Z,
    cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg q]

theorem movement :
    hsNorm (Z - Weighted.block B n Z) ≤ 86*Real.sqrt (cost B.G Z) + 203000*q := by
  have p := c.pos
  have a := distanceHeat B.powers n Z (mid B n Z)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [Weighted.block,Module.End.mul_apply]
  linarith only [a,c.toGainInputs.midpoint,c.pair,sq_nonneg q,cost_pos B.G Z,
    Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

theorem reach :
    length B.powers n (mid B n Z) ≤ 121*Real.sqrt (cost B.G Z) + 287000*q := by
  have p := c.pos
  apply (Heat.move B.powers n (mid B n Z) Z).trans
  apply (sq_le_sq₀ (add_nonneg (length_pos _ _ _) (hsNorm_nonneg _)) (by positivity)).mp
  linarith only [c.toGainInputs.midpoint,c.pair,sq_nonneg q,
    sq_nonneg (length B.powers n Z - hsNorm (Z-mid B n Z)),
    cost_pos B.G Z,Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

theorem lengths :
    let Y := Weighted.block B n Z
    let l := fun (i : Fin 4) => length B.powers n (act (out B i) Y)
    l 0 ≤ 15658*q ∧ l 1 ≤ 24595*q ∧ ∀ i, l i ≤ 25139*q := by
  let Y := Weighted.block B n Z
  have p := c.pos
  have h₀ : Compared B Y (q/2) := by
    have l : act (1 : UnitaryMatrix d) Y = Y := by
      change (1 : CMatrix d)*Y*star (1 : CMatrix d) = Y
      simp
    have m : Compared B (act 1 Y) (q/2) := Accel.from_suffix c.tests c.self 0
    rwa [l] at m
  have a : speed B.H Y ≤ 152*q := c.toGainInputs.atEnd
  have w (i : Fin 4) {v u : ℝ} (hv : 0 ≤ v)
      (hu : 202*(96/100*u^2 + 22000) + 104857600*(3/2)^2 ≤ v^2)
      (t : speed B.H (act (out B i) Y) ≤ u*q) :
      length B.powers n (act (out B i) Y) ≤ v*q := by
    apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
    have m := pow_le_pow_left₀ (speed_pos _ _) t 2
    rw [speed_sq,totalFive] at m
    have x := (c.moved_cost i).travel
    have y := c.future.powers ((sound_block B n).pos c.hp)
      ((sound_block B n).le_one c.hu) (some i)
    change cost B.powers (act (out B i) Y) ≤ 96/100*totalFive B.H (act (out B i) Y) + _ at y
    rw [totalFive] at y
    unfold Y at m y ⊢
    linarith only [y,m,x,
      mul_le_mul_of_nonneg_right hu (sq_nonneg q)]
  refine ⟨w 0 (u:=157) (by norm_num) (by norm_num) ?_,
    w 1 (u:=1371) (by norm_num) (by norm_num) ?_,?_⟩
  · exact (Hinge.rotate h₀ (by positivity)).trans (by linarith only [a])
  · exact (Hinge.shear h₀ (by positivity)).trans (by linarith only [a,p])
  · intro i
    apply w i (u:=1421) (by norm_num) (by norm_num)
    exact (spin c.tests c.self (by positivity) i).trans (by linarith only [c.toGainInputs.atEnd,p])

end Metered
theorem Metered.cross (c : Metered B n q Z) (i : Fin 4) {L : ℝ} (hl : L ≤ 25139)
    (w : length B.powers n (act (out B i) (Weighted.block B n Z)) ≤ L*q) :
    disp (B.G (Fin.natAdd 5 i)) (Weighted.block B n Z)^2 ≤
      (242*(L+3726))*Real.sqrt (cost B.G Z)*q + 18000000000*q^2 := by
  have u := c.toGainInputs.atMid i
  have b := c.reach
  have p := c.pos
  have t := mul_le_mul u b (length_pos _ _ _) (by positivity)
  have y := mul_le_mul b w (length_pos _ _ _) (by positivity)
  have g := oneSided (B.G (Fin.natAdd 5 i)) (X:=mid B n Z) (n:=n) (U:=B.powers)
  unfold Hinge.out at y
  rw [Weighted.block,Module.End.mul_apply] at y ⊢
  linarith only [g,t,y,pow_le_pow_left₀ (disp_pos _ _) u 2,sq_nonneg q,
    mul_le_mul_of_nonneg_right hl (sq_nonneg q)]

theorem Metered.gain (c : Metered B n q Z) :
    cost B.G (Weighted.block B n Z) ≤
      708758*Real.sqrt (cost B.G Z)*q + 2^32*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) c.toGainInputs.atEnd 2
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

#print axioms Metered.gain
end MIPStar.Connes.Phase3Obstruction.Positive

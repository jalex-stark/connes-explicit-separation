import Connes.Phase3Obstruction.FareTriple

/-! Smaller movement from the cyclic comparison. For positive
contractions the order charge controls half the squared displacement. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 15000
variable {d n : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {q : ℝ}

section
variable (c : Spur.Metered B n q Z)
include c

theorem pair :
    length B.powers n Z ^ 2 + length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 ≤
      2304 * cost B.G Z + 47000000000*q^2 := by
  have h : act (1 : UnitaryMatrix d) Z = Z := by
    change (1:CMatrix d)*Z*star (1:CMatrix d) = Z
    simp
  have z := c.active.powers c.hp c.hu none
  change cost B.powers (act 1 Z) ≤ 96/100*totalFive B.H (act 1 Z) + 22000*(3*q)^2 at z
  rw [h,total_eq] at z
  linarith only [z,c.lamp.travel,c.root.travel,B.split_cost Z,Fare.shears B Z,cost_pos B.shears Z,
    cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg q]

theorem movement :
    hsNorm (Z - Weighted.block B n Z) ≤ 48*Real.sqrt (cost B.G Z) + 219000*q := by
  have p := c.pos
  have a := distanceHeat B.powers n Z (mid B n Z)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [Weighted.block,Module.End.mul_apply]
  linarith only [a,Spur.GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),pair c,sq_nonneg q,cost_pos B.G Z,
    Real.sq_sqrt (cost_pos B.G Z),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]

end

theorem powers (h : Orders B q X) (hp : 0 ≤ X) (hu : X ≤ 1) (j : Option (Fin 4)) :
    let Y := act (view B j) X
    cost B.powers Y ≤ 96/100*totalFive B.H Y + 11000*q^2 := by
  let Y := act (view B j) X
  have p := (sound_act (view B j)).pos hp
  have u := (sound_act (view B j)).le_one hu
  have v (i : Fin 5) : disp (B.H i ^ 19) Y ^ 2 ≤ 2*q^2 := by
    have a := h j i
    rw [spotApply] at a
    have b := Positive.drift (B.H i ^ 19) p u
    dsimp only [Y]
    linarith only [a,b]
  have z (i : Fin 5) : (∑ t : Crown.Grid.F, disp (B.H i ^ t.val) Y^2) ≤
      364 * disp (B.H i) Y^2 + 800000 * q^2 := by
    linarith only [tightOrbit (B.H i) Y,v i]
  have t := sum_le_sum (s:=univ) (fun i _ => z i)
  rw [← B.sum_pow (fun z => disp z Y ^ 2),sum_add_distrib,← mul_sum,cost_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_ofNat] at t
  change cost B.powers Y ≤ 96/100*totalFive B.H Y + _
  unfold totalFive
  linarith only [t,show 0 ≤ ∑ i, disp (B.H i) Y ^ 2 from sum_nonneg fun _ _ => sq_nonneg _,
    sq_nonneg q]

#print axioms movement
#print axioms powers
end MIPStar.Connes.Phase3Obstruction.Fare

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

#print axioms powers
end MIPStar.Connes.Phase3Obstruction.Fare

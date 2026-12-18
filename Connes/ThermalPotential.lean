module

public import Connes.ThermalPair
public import Connes.Accel.Potential

@[expose] public section
/-! THERMAL §7. The quadratic potential used in the source lift
gives a pairing bound on the same channel, even on arbitrary matrices. -/

namespace MIPStar.Connes.Thermal

open ThomGame.Analysis Crown
open Accel (pot pot_bound pot_heat pot_rotate pot_start)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {V : Fin 6 → UnitaryMatrix d} {G : Fin 9 → UnitaryMatrix d}
    {L : Fin 5 → UnitaryMatrix d} {x : UnitaryMatrix d}
    {Φ : CMatrix d →CP CMatrix d}

omit [NeZero d] in
theorem pairing (F : CMatrix d → CMatrix d) (X : CMatrix d) (r : ℝ)
    (h : pot X (F X) ≤ 2*r) :
    (normalizedTrace (star X * (X - F X))).re ≤ r := by
  rw [← metric_complex,Form.sub',metric_self,(metric d).flip X (F X)]
  linarith only [h,pot_bound X (F X)]

theorem first_pair (hn : n ≤ 2^21) (hc : ∀ X, cost U X ≤ 6*∑ i, disp (L i) X^2)
    (X : CMatrix d) :
    (normalizedTrace (star X * (X - heat U n X))).re ≤ 2^33 * matrixCoordinateEnergy L X := by
  have k := hc X
  rw [cost_sum] at k
  norm_num at k
  have ht := pot_heat U X X n
  have hu := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2^21 by exact_mod_cast hn)
    (cost_pos U X)
  rw [← cost_egy]
  apply pairing
  linarith only [ht,hu,pot_start X,k,cost_pos L X]

def PotBound (G : Fin 9 → UnitaryMatrix d) (Φ : CMatrix d →CP CMatrix d) : Prop :=
  ∀ X Y, pot X (Φ Y) ≤ pot X Y + 4*2^21*216*cost G X

theorem pot_cycle (hn : n ≤ 2^21)
    (he : ∀ Y, Φ Y = heat U n (rotateMap x (heat V n Y)))
    (split : ∀ X, cost U X + cost V X + disp x X^2 ≤ 216*cost G X) :
    PotBound G Φ := by
  intro X Y
  rw [he]
  have t := pot_heat U X (rotateMap x (heat V n Y)) n
  have r := pot_rotate x X (heat V n Y)
  have b := pot_heat V X Y n
  have k := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2^21 by exact_mod_cast hn)
    (add_nonneg (cost_pos U X) (cost_pos V X))
  linarith only [t,r,b,k,split X,sq_nonneg (disp x X)]

omit [NeZero h] [NeZero d] in
theorem iterate_pair (a : PotBound G Φ) (X : CMatrix d) :
    (normalizedTrace (star X * (X - chain Φ 9 X))).re ≤ 2^33 * matrixCoordinateEnergy G X := by
  have k (j : ℕ) : pot X (chain Φ j X) ≤ j*(4*2^21*216*cost G X) := by
    induction j with
    | zero =>
      change pot X X ≤ _
      rw [pot_start,Nat.cast_zero,zero_mul]
    | succ j ih =>
      rw [chain_last,Nat.cast_succ,add_mul,one_mul]
      exact (a _ _).trans (add_le_add ih le_rfl)
  have hk := k 9
  rw [Nat.cast_ofNat] at hk
  rw [← cost_egy]
  apply pairing
  linarith only [hk,cost_pos G X]

theorem base_pair (B : Base d) (hn : n ≤ 2^21) : PotBound B.G (B.smooth n) := by
  refine pot_cycle (U := B.powers) (V := B.shears) (x := B.r) hn (B.smooth_eq n) ?_
  intro X
  have h := B.powers_le X
  rw [cost_sum] at h
  norm_num at h
  linarith only [h,B.split_cost X,B.shears_le X,cost_pos B.shears X,sq_nonneg (disp B.r X)]

theorem six_pair (B : Weighted.Six d) (hn : n ≤ 2^21) : PotBound B.G (B.channel n) := by
  refine pot_cycle (U := B.powers) (V := B.shears) (x := B.r) hn (B.channel_eq n) ?_
  intro X
  have h := SixGap.powers_le B X
  rw [cost_sum] at h
  norm_num at h
  linarith only [h,SixGap.split_cost B X,SixGap.shears_le B X,cost_pos B.shears X,
    sq_nonneg (disp B.r X)]

#print axioms first_pair
#print axioms iterate_pair
#print axioms six_pair
end MIPStar.Connes.Thermal

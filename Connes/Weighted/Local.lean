module

public import Connes.Weighted.Tests
public import Connes.Weighted.Pointwise
public import Connes.FiveSharp.Final
public import Connes.CrownRelative

@[expose] public section
/-! The two pointwise weak gap inequalities on a tested matrix. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown FiveSharp
variable {d : ℕ} {B : Base d} {X : CMatrix d} {e a : ℝ}

theorem pair_action {x y : UnitaryMatrix d} (hx : IsSelfAdjoint X)
    (h : WeightedNear X e x y) : hsNorm (act x X - act y X) ≤ 2 * e :=
  (weighted_conjugate x y hx).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem Pass.action {p : Test d} (h : Pass X e p) (hx : IsSelfAdjoint X) :
    hsNorm (act p.1 X - act p.2 X) ≤ 2*e := pair_action hx h

theorem Tested.shift_bound (h : Tested B X e) (hx : IsSelfAdjoint X) (i j : Fin 5) :
    Shift (2*e) (B.H i) (B.H j) X :=
  ⟨fun n a b c => ⟨(h.shift (i,j,0,n,a,b,c)).action hx, (h.shift (i,j,1,n,a,b,c)).action hx⟩,
   fun n a b c => ⟨(h.shift (i,j,2,n,a,b,c)).action hx, (h.shift (i,j,3,n,a,b,c)).action hx⟩⟩

theorem square_gap_err (ha : 0 ≤ a) :
    (512 * budget 5470 a)^2 ≤ (budget 5440 a)^2 :=
  pow_le_pow_left₀ (mul_nonneg (by norm_num) (budget_nonneg _ ha))
    (budget_scale (m:=9) ha (by norm_num) (by decide)) _

theorem Tested.gapT (h : Tested B X (budget 5470 a)) (ha : 0 ≤ a)
    (hx : IsSelfAdjoint X) : AtGap B.shears X ((budget 5440 a)^2) :=
  (shear_pointwise B.shears hx (budget_nonneg _ ha) h.shear).trans
    (add_le_add_right (square_gap_err ha) _)

theorem Tested.gapH [NeZero d] (h : Tested B X (budget 5470 a)) (ha : 0 ≤ a)
    (hx : IsSelfAdjoint X) : AtGap B.powers X ((budget 5440 a)^2) := by
  have hp := FiveSharp.pointwise B X (h.shift_bound hx)
  unfold AtGap
  linarith only [hp, matrixCoordinateEnergy_nonneg B.powers X, square_gap_err ha,
    sq_nonneg (budget 5470 a)]

#print axioms Tested.gapT
#print axioms Tested.gapH
end MIPStar.Connes.Weighted

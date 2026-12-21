import Connes.Weighted.Tests
import Connes.Weighted.Pointwise
import Connes.FiveSharp.Final
import Connes.CrownSpare

/-! The two pointwise weak gap inequalities on a tested matrix. -/
namespace MIPStar.Connes.Weighted

open AltPort Crown FiveSharp
variable {d : ℕ} {B : Base d} {X : CMatrix d} {e a : ℝ}

theorem pair_action {x y : UnitaryMatrix d} (hx : IsSelfAdjoint X)
    (h : WeightedNear X e x y) : hsNorm (act x X - act y X) ≤ 2 * e :=
  (weighted_conjugate x y hx).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem Pass.action {p : Test d} (h : Pass X e p) (hx : IsSelfAdjoint X) :
    hsNorm (act p.1 X - act p.2 X) ≤ 2*e := pair_action hx h

end MIPStar.Connes.Weighted

import Connes.Weighted.Local

/-! Averaging at a single tested matrix. Compare CrownTwirlBound. -/
namespace MIPStar.Connes.Weighted

open AltPort Crown ConnesSeven
variable {d : ℕ} {B : Base d} {X : CMatrix d} {e s : ℝ}

theorem compare_disp {x y : UnitaryMatrix d}
    (h : hsNorm (act x X - act y X) ≤ 2*e) :
    disp x X ≤ disp y X + 2*e :=
  (triangle _ (act y X) _).trans ((add_le_add_left h _).trans_eq (add_comm _ _))

theorem Pass.disp {p : Test d} (h : Pass X e p) (hx : IsSelfAdjoint X) :
    Crown.disp p.1 X ≤ Crown.disp p.2 X + 2*e :=
  compare_disp (h.action hx)

end MIPStar.Connes.Weighted

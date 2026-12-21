import Connes.CrownDirichlet

/-! Relative smoothing. Use the displacement of the initial vector to
center the pairing at both ends of a one-sided action. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section
variable {d h : ℕ}

theorem disp_sub (x : UnitaryMatrix d) (X Y : CMatrix d) :
    disp x (X-Y) ≤ disp x X + disp x Y := by
  rw [disp,map_sub,sub_sub_sub_comm]
  exact (triangle _ 0 _).trans (by rw [sub_zero,zero_sub,hsNorm_neg]; exact le_rfl)

variable [NeZero d] [NeZero h]

end
end MIPStar.Connes.Crown

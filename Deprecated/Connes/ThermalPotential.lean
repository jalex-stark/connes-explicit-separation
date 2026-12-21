import Connes.ThermalPotential
import Deprecated.Connes.ThermalReady
import Deprecated.Connes.Weighted.Channels

/-! Declarations formerly in `Connes.ThermalPotential` that no main theorem uses. -/

/-! THERMAL §7. The quadratic potential used in the source lift
gives a pairing bound on the same channel, even on arbitrary matrices. -/

namespace MIPStar.Connes.Thermal

open AltPort Crown
open Accel (pot pot_bound pot_heat pot_rotate pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {V : Fin 6 → UnitaryMatrix d} {G : Fin 9 → UnitaryMatrix d}
    {L : Fin 5 → UnitaryMatrix d} {x : UnitaryMatrix d}
    {Φ : CMatrix d →CP CMatrix d}

theorem base_pair (B : Base d) (hn : n ≤ 2^21) : PotBound B.G (B.smooth n) := by
  refine pot_cycle (U := B.powers) (V := B.shears) (x := B.r) hn (B.smooth_eq n) ?_
  intro X
  have h := B.powers_le X
  rw [cost_sum] at h
  norm_num at h
  linarith only [h,B.split_cost X,B.shears_le X,cost_pos B.shears X,sq_nonneg (disp B.r X)]

end MIPStar.Connes.Thermal

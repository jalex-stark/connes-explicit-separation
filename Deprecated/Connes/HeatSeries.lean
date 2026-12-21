import Connes.HeatSeries
import Deprecated.Connes.ThermalPotential

/-! Declarations formerly in `Connes.HeatSeries` that no main theorem uses. -/

/-! HEAT §2. Compare the five inputs with the expanded 95-letter average. -/
namespace MIPStar.Connes.Heat
open AltPort Crown Crown.Grid Finset Weighted
variable {d : ℕ} {L : Fin 5 → UnitaryMatrix d} {U : Fin 95 → UnitaryMatrix d} {δ : ℝ}

theorem base_series {B : Base d} (g : B.Inputs δ) : Series B.H B.powers δ :=
  ⟨B.sum_pow,g.orders⟩

namespace Series
variable (a : Series L U δ)
include a

end Series

end MIPStar.Connes.Heat

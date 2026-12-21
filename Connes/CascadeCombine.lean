import Connes.CascadeBudget

/-! CASCADE §3. A superlinear gain in the number of correct bits
when the source tolerance is much smaller than the starting error. -/
namespace MIPStar.Connes.Cascade

open AltPort Crown Finset
open Accel (Estimate cost_move)

variable {d h n : ℕ} {Z X Y : CMatrix d} {q e : ℝ}
  {U : Fin h → UnitaryMatrix d} {V : Fin 6 → UnitaryMatrix d}
  {G : Fin 9 → UnitaryMatrix d} {L : Fin 5 → UnitaryMatrix d} {r : UnitaryMatrix d}

structure Motion (G : Fin 9 → UnitaryMatrix d) (q : ℝ) (Z Y : CMatrix d) : Prop where
  distance : hsNorm (Z-Y) ≤ 486*Real.sqrt (cost G Z) + 2^22*q
  gain : cost G Y ≤ 2^30*Real.sqrt (cost G Z)*q + 2^44*q^2

variable [NeZero d] [NeZero h]

end MIPStar.Connes.Cascade

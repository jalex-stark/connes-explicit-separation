import Connes.HeatSign
import Connes.SplitGap.Stacked
import Connes.SingleVar.Scale
import Connes.JointTest.Seed
import Connes.CommonCut.Reserve
import Connes.TallGap.Stacked
import Connes.Pulse.Pair
import Connes.JointTest.Allowance
import Connes.ResidueGap
import Connes.ThermalPotential
import Connes.SignWalk.Main
import Connes.RaceMatch.Final

/-! HEAT §6. Apply the newer split-gap matching bound. -/
namespace MIPStar.Connes.Heat
open Crown AltPort

def Denial (m : ℕ) : Prop :=
  ∀ {d : ℕ} [NeZero d] {B : Weighted.Six d}, B.Inputs (tiny m) (tiny 15) → False

end MIPStar.Connes.Heat

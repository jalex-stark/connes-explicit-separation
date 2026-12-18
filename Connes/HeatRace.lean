module

public import Connes.HeatSign
public import Connes.SplitGap.Stacked
public import Connes.SingleVar.Scale
public import Connes.JointTest.Seed
public import Connes.CommonCut.Reserve
public import Connes.TallGap.Stacked
public import Connes.Pulse.Pair
public import Connes.JointTest.Allowance
public import Connes.ResidueGap
public import Connes.ThermalPotential
public import Connes.SignWalk.Main
public import Connes.RaceMatch.Final

@[expose] public section
/-! HEAT §6. Apply the newer split-gap matching bound. -/
namespace MIPStar.Connes.Heat
open Crown ThomGame.Analysis

def Denial (m : ℕ) : Prop :=
  ∀ {d : ℕ} [NeZero d] {B : Weighted.Six d}, B.Inputs (tiny m) (tiny 15) → False

end MIPStar.Connes.Heat

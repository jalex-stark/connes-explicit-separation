module

public import Connes.CascadeIterate
public import Connes.FiveSharp.Five
public import Connes.ShearSharp.Final
public import Connes.SixChannel
public import Connes.SixGate
public import Connes.Weighted.Itinerary
public import Connes.Weighted.Propagate
public import Connes.Accel.SumPath
public import Connes.Accel.Base
public import Connes.Weighted.Advance
public import Connes.Accel.Sharp
public import Connes.Weighted.Weight
public import Connes.Weighted.Phase
public import Connes.Accel.Six
public import Connes.Twins.Blocks
public import Connes.Twins.Amp
public import Connes.Twins.Signs
public import Connes.Stack.Column
public import Connes.Refine.Interface
public import Connes.GyzInterface
public import Connes.Twins.Change
public import Connes.Twins.Product
public import Connes.Stack.Edit
public import Connes.Twins.Normalize
public import Connes.Stack.Final
public import Connes.Stack.Cutoff
public import Connes.Stack.Prune
public import Connes.Stack.Expansion
public import Connes.CrownReady
public import Connes.Refine.Recover
public import Connes.Accel.Balanced
public import Connes.FineCut.Schedule
public import Connes.FineCut.Coarea
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.FineCut.Trial
public import Connes.Refine.Layer
public import Connes.Refine.Mass
public import Connes.Refine.Reconstruct
public import Connes.Relax.Prepare
public import Connes.Relax.Domain
public import Connes.Ease.Support
public import Connes.CrownFinish
public import Connes.Relax.Shift
public import Connes.Ramp.Test
public import Connes.Ramp.Parameters
public import Connes.Accel.Ledger
public import Connes.Accel.Controls
public import Connes.CascadeRun
public import Connes.Accel.Fee
public import Connes.TerminalLink
public import Connes.TerminalData
public import Connes.TerminalNormalize
public import Connes.TerminalRegular
public import Connes.Survey.Candidate
public import Connes.Survey.Marker
public import Connes.Radius.Coverage
public import Connes.Ramp.Stage
public import Connes.Radius.Transport
public import Connes.Radius.Bills
public import Connes.Stack.Build
public import Connes.ResetMain
public import Connes.Remedy.Weak
public import Connes.Remedy.Corner
public import Connes.Remedy.Blend
public import Connes.Charge.Weak
public import Connes.SixRepair.Rate
public import Connes.Moment.Channel
public import Connes.FineCut.Exclusion

@[expose] public section
/-! TERMINAL §12. The paired channel suffices for both algebras.
The six-letter obstruction uses the same marked row as CASCADE. -/
namespace MIPStar.Connes.Terminal

open ThomGame.Analysis Crown
noncomputable section

def Provides (p : Profile) (r : ℕ) : Prop :=
  ∀ {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d),
    Thermal.Paired U (tiny r) → ∃ A, Regular p (fun i => Relax.pad d (U i)) A

variable {p : Profile} {r : ℕ}

end
end MIPStar.Connes.Terminal

namespace MIPStar.Connes.Crown

open Terminal

end MIPStar.Connes.Crown

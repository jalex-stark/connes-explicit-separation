import Connes.CascadeIterate
import Connes.FiveSharp.Five
import Connes.ShearSharp.Final
import Connes.SixChannel
import Connes.SixGate
import Connes.Weighted.Itinerary
import Connes.Weighted.Propagate
import Connes.Accel.SumPath
import Connes.Accel.Base
import Connes.Weighted.Advance
import Connes.Accel.Sharp
import Connes.Weighted.Weight
import Connes.Weighted.Phase
import Connes.Accel.Six
import Connes.Twins.Blocks
import Connes.Twins.Amp
import Connes.Twins.Signs
import Connes.Stack.Column
import Connes.Refine.Interface
import Connes.GyzInterface
import Connes.Twins.Change
import Connes.Twins.Product
import Connes.Stack.Edit
import Connes.Twins.Normalize
import Connes.Stack.Final
import Connes.Stack.Cutoff
import Connes.Stack.Prune
import Connes.Stack.Expansion
import Connes.CrownReady
import Connes.Refine.Recover
import Connes.Accel.Balanced
import Connes.FineCut.Schedule
import Connes.FineCut.Coarea
import Connes.SmoothCover.Family
import Connes.Cover.Coverage
import Connes.Resolve.Inverse
import Connes.Refine.Variance
import Connes.Refine.Round
import Connes.FineCut.Trial
import Connes.Refine.Layer
import Connes.Refine.Mass
import Connes.Refine.Reconstruct
import Connes.Relax.Prepare
import Connes.Relax.Domain
import Connes.Ease.Support
import Connes.CrownFinish
import Connes.Relax.Shift
import Connes.Ramp.Test
import Connes.Ramp.Parameters
import Connes.Accel.Ledger
import Connes.Accel.Controls
import Connes.CascadeRun
import Connes.Accel.Fee
import Connes.TerminalLink
import Connes.TerminalData
import Connes.TerminalNormalize
import Connes.TerminalRegular
import Connes.Survey.Candidate
import Connes.Survey.Marker
import Connes.Radius.Coverage
import Connes.Ramp.Stage
import Connes.Radius.Transport
import Connes.Radius.Bills
import Connes.Stack.Build
import Connes.ResetMain
import Connes.Remedy.Weak
import Connes.Remedy.Corner
import Connes.Remedy.Blend
import Connes.Charge.Weak
import Connes.SixRepair.Rate
import Connes.Moment.Channel
import Connes.FineCut.Exclusion

/-! TERMINAL §12. The paired channel suffices for both algebras.
The six-letter obstruction uses the same marked row as CASCADE. -/
namespace MIPStar.Connes.Terminal

open AltPort Crown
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

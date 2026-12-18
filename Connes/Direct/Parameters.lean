import Connes.TerminalLink
import Connes.Twins.Blocks
import Connes.Twins.Amp
import Connes.Twins.Signs
import Connes.TerminalData
import Connes.Twins.Change
import Connes.TerminalNormalize
import Connes.CrownReady
import Connes.Stack.Cutoff
import Connes.TerminalRegular
import Connes.Ramp.Round
import Connes.Climb.Parameters
import Connes.SixRepair.Rate
import Connes.Layered.Exclusion
import Connes.Layered.Dilute
import Connes.Pulse.Family
import Connes.Pulse.Rounding
import Connes.Survey.Candidate
import Connes.FineCut.Coarea
import Connes.Refine.Interface
import Connes.FineCut.Schedule
import Connes.GyzInterface
import Connes.Survey.Marker
import Connes.SmoothCover.Family
import Connes.Cover.Coverage
import Connes.Resolve.Inverse
import Connes.Refine.Variance
import Connes.Refine.Round
import Connes.Refine.Mass
import Connes.Pulse.Pair
import Connes.Radius.Transport
import Connes.Radius.Bills
import Connes.Stack.Build
import Connes.ResetMain
import Connes.Remedy.Weak
import Connes.Remedy.Corner
import Connes.Remedy.Blend
import Connes.Charge.Weak

/-!
# Separate the transport estimates from the signed comparison

The transport data are exactly Terminal.Profile. The estimates of
TerminalMove and TerminalRegular use only the following fields.
-/
namespace MIPStar.Connes.Direct

open Terminal
noncomputable section

structure Admissible (p : Profile) : Prop where
  factor : 0 < p.factor
  cut : 0 ≤ p.cut
  error : 0 ≤ p.error
  move : 0 ≤ p.move
  omitCost : 0 ≤ p.omitCost
  energy : 0 < p.energy
  distance : 0 < p.distance
  spare : p.rounding ≤ (1/2)^43
  joint : 2*p.cut^2 + 2*p.rounding ≤ p.move^2
  compression : 2*((1/2)^43 + p.lost + p.rounding) ≤ p.omitCost^2
  near : p.omitCost + p.factor * (2*p.move) + p.error ≤ p.distance
  inclusion : 2*(p.error + 2*p.move) ≤ p.energy
  propagate : 128*Crown.tiny 42 ≤ p.energy

/-- Full signed conjugation, including correction of the generator. -/
def frame (p : Profile) := (p.price*93 + 24)*p.energy + p.distance

/-- The gradient test costs a factor at most 7/2, since (7/2)² ≥ 12. -/
def trial (p : Profile) := p.price*(7/2*frame p + 24*p.energy) + p.distance

def backSq (p : Profile) :=
  4*(frame p)^2 + 2*(12*(2*p.nested)^2 + (trial p)^2)

def back (p : Profile) (a : ℝ) := (2*a+2*p.nested) + 24*p.energy

structure Budget (p : Profile) (a : ℝ) : Prop extends Admissible p where
  pos : 0 ≤ a
  lift : backSq p ≤ a^2
  bound : 5*p.energy + 2*(p.price*(3*Crown.tiny 15)+p.distance + back p a) ≤ 49/100

end
end MIPStar.Connes.Direct

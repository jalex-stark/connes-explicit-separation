module

public import Connes.TerminalLink
public import Connes.Twins.Blocks
public import Connes.Twins.Amp
public import Connes.Twins.Signs
public import Connes.TerminalData
public import Connes.Twins.Change
public import Connes.TerminalNormalize
public import Connes.CrownReady
public import Connes.Stack.Cutoff
public import Connes.TerminalRegular
public import Connes.Ramp.Round
public import Connes.Climb.Parameters
public import Connes.SixRepair.Rate
public import Connes.Layered.Exclusion
public import Connes.Layered.Dilute
public import Connes.Pulse.Family
public import Connes.Pulse.Rounding
public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface
public import Connes.Survey.Marker
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.Refine.Mass
public import Connes.Pulse.Pair
public import Connes.Radius.Transport
public import Connes.Radius.Bills
public import Connes.Stack.Build
public import Connes.ResetMain
public import Connes.Remedy.Weak
public import Connes.Remedy.Corner
public import Connes.Remedy.Blend
public import Connes.Charge.Weak

@[expose] public section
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

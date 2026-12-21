import Connes.Direct.Parameters
import Deprecated.Connes.TerminalLink
import Deprecated.Connes.Twins.Blocks
import Deprecated.Connes.Twins.Amp
import Deprecated.Connes.TerminalData
import Deprecated.Connes.Twins.Change
import Deprecated.Connes.TerminalNormalize
import Deprecated.Connes.CrownReady
import Deprecated.Connes.Stack.Cutoff
import Deprecated.Connes.TerminalRegular
import Deprecated.Connes.ResetMain
import Deprecated.Connes.Refine.Reconstruct

/-! Declarations formerly in `Connes.Direct.Parameters` that no main theorem uses. -/

/-!
# Separate the transport estimates from the signed comparison

The transport data are exactly Terminal.Profile. The estimates of
TerminalMove and TerminalRegular use only the following fields.
-/
namespace MIPStar.Connes.Direct

open Terminal
noncomputable section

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

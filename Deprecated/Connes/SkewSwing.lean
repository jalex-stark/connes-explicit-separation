import Connes.SkewSwing
import Deprecated.Connes.SkewHeat
import Deprecated.Connes.ATCutSwing.Smoother
import Deprecated.Connes.PullFit.FourBudget
import Deprecated.Connes.SignWalk.Main
import Deprecated.Connes.WireSound
import Deprecated.Connes.ClipMeet
import Deprecated.Connes.DuoData
import Deprecated.Connes.DuoEncode
import Deprecated.Connes.Cove57Links
import Deprecated.Connes.WirePerfect
import Deprecated.Connes.Sync.Raw
import Deprecated.Connes.Cove57Perfect
import Deprecated.Connes.WideStripe
import Deprecated.Connes.Sail.Lift
import Deprecated.Connes.Arch.Program
import Deprecated.Connes.Narrow.Program
import Deprecated.Connes.MuxMain
import Deprecated.Connes.Binary.Main

/-! Declarations formerly in `Connes.SkewSwing` that no main theorem uses. -/

/-! SKEW §6. Both padded estimates use the same underlying
channel theorem. Apply the balanced extraction only once. -/
namespace MIPStar.Connes.Skew
open Crown ATCutSwing

theorem base44 : BasePair (tiny 109) (tiny 65) := by
  intro d hd B h
  exact base_pair h (by decide) le_rfl

end MIPStar.Connes.Skew

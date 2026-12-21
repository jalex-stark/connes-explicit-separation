import Connes.ATCutSwing.Smoother
import Deprecated.Connes.ShortBand.Global
import Deprecated.Connes.ATCutTwirl.Main
import Deprecated.Connes.CapPrice.Pooled
import Deprecated.Connes.RaceMatch.Mixing
import Deprecated.Connes.JointTest.Seed
import Deprecated.Connes.HeatMove
import Deprecated.Connes.SlopeCut.Path
import Deprecated.Connes.FreshGap.Retrieval
import Deprecated.Connes.ProbeWindow.Repair
import Deprecated.Connes.BroadClip.Leak

/-! Declarations formerly in `Connes.ATCutSwing.Smoother` that no main theorem uses. -/

/-!
# Uniform smoothing at one tolerance

Apply the very same two-channel theorem on the original dimension
and on the common identity extension. This requires no second rate
conversion. For the six-unitary relation only strong unsigned inputs
are sent to the smoother.
-/
namespace MIPStar.Connes.ATCutSwing
open Crown Weighted AltPort

def BasePair (δ β : ℝ) : Prop :=
  ∀ {d : ℕ} [NeZero d] {B : Base d}, B.Inputs δ →
    Heat.Paired B.H β ∧ Heat.Paired B.G β

variable {δ η β : ℝ}

end MIPStar.Connes.ATCutSwing

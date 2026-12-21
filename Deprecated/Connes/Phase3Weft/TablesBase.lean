import Deprecated.Connes.Phase3Weft.Stand
import Connes.Phase3Weft.Scoring
import Connes.Phase3Weft.Recover
import Connes.Phase3Gap.Minor
import Connes.Braid.Vector
import Connes.Phase3Gap.Chord
import Connes.BlockBias.SaberVector
import Connes.SaberSeal
import Connes.Braid.FrameCycles
import Connes.Phase3Gap.Six
import Connes.Braid.FrameEdges
import Connes.FocusWitness
import Connes.SaberEdges
import Connes.BlockBias.SaberRead
import Connes.BlockBias.SaberPeriod
import Connes.Phase3Gap.Sectors
import Connes.Phase3Gap.NewForce
import Deprecated.Connes.Fold65Size
import Connes.Fold65Perfect
import Deprecated.Connes.Braid.FrameSize
import Connes.Braid.FramePerfect
import Connes.SaberBoard
import Connes.Tradeoff.Saber39x40

/-! Read the six four-answer tables at any rectangular exclusion radius. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Tradeoff Crown
variable {r : ℕ}
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem left_perfect : Weft.Perfect Saber39x40.board := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  exact play_perfect Saber39x40.valid v.base.nontrivial v.base.involution v.base.central
    (Saber.magic v) (Saber.fits v)

theorem equal_count : Weft.Equal.board.samples.length = 164 := by decide +kernel
theorem left_count : Saber39x40.board.samples.length = 157 := by decide +kernel
theorem right_count : Saber.Balance.board.samples.length = 157 := by decide +kernel

end MIPStar.Connes.Phase3Weft

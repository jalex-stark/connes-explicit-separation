import Connes.BlockWing.SpanCheck
import Connes.BlockWing.SpanStage0
import Connes.BlockWing.SpanStage1
import Connes.BlockWing.SpanFinish

/-! Quantitative separation in the two games. -/
namespace MIPStar.Connes.BlockWing.Span

open Prism

theorem path : Chain scheme find 2 84 :=
  Chain.extend (Chain.extend (BlockWing.start good) good stage0) good stage1

theorem obstruction {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Forbids scheme find (cost r 30 8 84) :=
  forbids path all_done finish supplied permits enough Twine.Pins.usable
    Twine.Frame.canRead (by norm_num) h

end MIPStar.Connes.BlockWing.Span

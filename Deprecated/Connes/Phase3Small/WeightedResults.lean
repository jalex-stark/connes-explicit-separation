import Connes.Phase3Small.WeightedResults
import Deprecated.Connes.Phase3Small.BendClosed
import Deprecated.Connes.Phase3Small.KnotClosed
import Deprecated.Connes.Phase3Small.FoilClosed
import Deprecated.Connes.Phase3Small.CordClosed
import Deprecated.Connes.Phase3Small.HalfClosed
import Deprecated.Connes.Phase3Small.ReedClosed
import Deprecated.Connes.Phase3Small.Basis
import Deprecated.Connes.SaberSmall
import Deprecated.Connes.ShardGame

/-! Declarations formerly in `Connes.Phase3Small.WeightedResults` that no main theorem uses. -/

/-! The original and compressed games with weighted transport.
The first specialization retains arbitrary Weft and witness bounds. -/
namespace MIPStar.Connes.Phase3Small.Weighted
open Crown
set_option maxRecDepth 16384
set_option maxHeartbeats 350000

variable {r b : ℕ}

theorem paper : Duo.Result Double.First.small 61 58 526 := paper_at (r:=192) Carry.no

theorem balanced : Duo.Result Shard.Borrow.small 58 58 526 := balanced_at (r:=192) Carry.no

theorem saber : Duo.Result Shard.SaberCase.small 58 55 576 := saber_at (r:=192) Carry.no

theorem trade : Duo.Result Tradeoff.Shard55.small 58 55 576 := trade_at (r:=192) Carry.no

theorem half : Duo.Result Half.small 57 55 576 := half_at (r:=192) Carry.no

theorem foil : Duo.Result Foil.small 57 53 577 := foil_at (r:=192) Carry.no

theorem knot : Duo.Result Knot.small 56 56 526 := knot_at (r:=192) Carry.no

theorem bend : Duo.Result Bend.small 52 55 576 := bend_at (r:=192) Carry.no

theorem cord : Duo.Result Cord.small 54 55 527 := cord_at (r:=192) Carry.no

theorem reed : Duo.Result Reed.small 54 53 527 := reed_at (r:=192) Carry.no

end MIPStar.Connes.Phase3Small.Weighted

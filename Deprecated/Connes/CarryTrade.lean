import Deprecated.Connes.CarryGames
import Connes.Tradeoff.Shard55
import Connes.Tradeoff.Single10
import Connes.Tradeoff.Single11
import Connes.Tradeoff.Single13x8
import Connes.Tradeoff.Single14x8
import Connes.Tradeoff.Single17x12
import Connes.Tradeoff.SingleWing
import Deprecated.Connes.BlockWing.SpanCheck
import Deprecated.Connes.BlockBias.Read
import Deprecated.Connes.ShardRules
import Deprecated.Connes.Fold65Links

/-! Apply Carry.no to the seven separate tradeoff layouts with their own result types. -/
namespace MIPStar.Connes.Carry
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open Tradeoff

/-- Alternative 58 × 55 physical assignment. -/
theorem other : Duo.Result Shard55.small 58 55 612 := Shard55.at_threshold (r:=192) no

/-- Balanced single-square game. -/
theorem ten : Single.Result Single10.game 10 10 583 := Single10.at_threshold (r:=192) no

/-- Single-square game on Weft.Equal. -/
theorem eleven : Single.Result Single11.game 11 11 533 := Single11.at_threshold (r:=192) no

/-- Single-square game on the direct Saber program. -/
theorem thirteen : Single.Result Single13x8.game 13 8 571 := Single13x8.at_threshold (r:=192) no

/-- Single-square game on Braid.Frame. -/
theorem fourteen : Single.Result Single14x8.game 14 8 521 := Single14x8.at_threshold (r:=192) no

/-- Single-square game on Fold65. -/
theorem seventeen : Single.Result Single17x12.game 17 12 484 := Single17x12.at_threshold (r:=192) no

/-- Asymmetric single-square game with eight answers for the second player. -/
theorem singleWing : SingleRect.Result SingleWing.game 13 16 788 :=
  SingleWing.at_threshold (r:=192) no

end MIPStar.Connes.Carry

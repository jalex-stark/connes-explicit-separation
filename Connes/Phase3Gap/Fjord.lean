import Connes.CrownTuned
import Connes.DoubleGames
import Connes.DuoComplete
import Connes.Phase3Gap.Corn
import Connes.Phase3Gap.CruxZephyr
import Connes.Phase3Gap.EstuaryReader
import Connes.Phase3Gap.FlintBinary
import Connes.Phase3Gap.OspreyGame
import Connes.Phase3Gap.PilotFlat
import Connes.Phase3Gap.PointFlint
import Connes.Phase3Gap.SilkFlat
import Connes.Phase3Gap.SpokeReader
import Connes.Phase3Obstruction.FlintResult
import Connes.Phase3Small.WeightedResults
import Connes.Phase3Wing.HeddleWing
import Connes.Phase3Wing.Nacre
import Connes.SaberBoard
import Connes.SquareRect
import Connes.Tradeoff.Shard55
import Connes.Tradeoff.Single
import Connes.Tradeoff.Single10
import Connes.Tradeoff.Single11
import Connes.Tradeoff.Single13x8
import Connes.Tradeoff.Single14x8
import Connes.Tradeoff.Single17x12
import Connes.Tradeoff.SingleRect
import Connes.Tradeoff.SingleWing
/-! Explicit bounds at tolerance (1/2)^125, including the statement of each game. -/
namespace MIPStar.Connes.Phase3Gap.Fjord
open Phase3Small Tradeoff
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000


theorem paper : Duo.Result Double.First.small 61 58 302 :=
  Osprey.paper_at (b:=52) (r:=125) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num [Crown.tiny]) (by norm_num)

theorem trade : Duo.Result Tradeoff.Shard55.small 58 55 346 :=
  Phase3Small.Weighted.trade_of (b:=11) (r:=125) (SpokeReader.saberRows Saber.Balance.valid) Phase3Obstruction.no125

theorem ten : Single.Result Single10.game 10 10 317 :=
  Silk.Single10_direct (i:=125) (b:=67) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125

theorem eleven : Single.Result Single11.game 11 11 294 :=
  Silk.Single11_fixed (i:=125) (b:=44) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)

theorem thirteen : Single.Result Single13x8.game 13 8 317 :=
  Silk.Single13x8_direct (i:=125) (b:=67) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125

theorem fourteen : Single.Result Single14x8.game 14 8 294 :=
  Silk.Single14x8_fixed (i:=125) (b:=44) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)

theorem seventeen : Single.Result Single17x12.game 17 12 290 :=
  Silk.Single17x12_fixed (i:=125) (b:=40) (C:=66) FastFold.fixed (by norm_num) (by norm_num)

theorem wing : SingleRect.Result SingleWing.game 13 16 355 :=
  Phase3Wing.Heddle.routed_of (r:=125) Point.no125

/-- Three and two answers with 97 × 60 questions. -/
theorem nacre : Phase3Wing.Harp.Result Phase3Wing.Nacre.game 97 60 260 943 342 :=
  Phase3Wing.Nacre.point_of (r:=125) Point.no125

/-- Two answers for each player. The commuting value is 3059/3222, below 1. -/
theorem silicaBalanced : FlintBinary.Result Phase3Wing.Silica.balanced 108 109 349 :=
  FlintBinary.balanced (r:=125) Point.no125

end MIPStar.Connes.Phase3Gap.Fjord

import Connes.Phase3Gap.OspreyGame
import Connes.Phase3Wing.IrisRoute
import Connes.Phase3Wing.PlumGrid
import Connes.Phase3Gap.PilotDesk
import Connes.Phase3Gap.PilotRay
import Connes.Phase3Gap.PilotScore
import Connes.Phase3Gap.PilotSingle
import Connes.Phase3Gap.PilotBundle
import Connes.Phase3Gap.PilotFlat
import Connes.Phase3Gap.PilotSilkSlim
import Connes.Phase3Gap.PilotSilkBundle
import Connes.Phase3Gap.PilotSail
import Connes.Phase3Gap.FlintBinary
import Connes.Phase3Gap.CruxZephyr
import Connes.Phase3Gap.Corn
import Connes.Phase3Gap.PilotSkiff
import Connes.Phase3Gap.PilotDory
import Connes.Phase3Gap.Binary
import Connes.Phase3Wing.Harp
import Connes.Phase3Wing.LaceTaper
import Connes.Phase3Wing.LaceTwine
import Connes.Phase3Gap.DockThirtyTwoGame
import Connes.Phase3Gap.DockTwentyFourGame
import Connes.Phase3Gap.DockEighteenGame
import Connes.Phase3Gap.DockSixteenGame
import Connes.Phase3Gap.DockFourteenGame
import Connes.Phase3Gap.DockTwelveGame
import Connes.Phase3Gap.DockElevenGame
import Connes.Phase3Gap.QuayNineGame
import Connes.Phase3Gap.QuayEightGame
import Connes.Phase3Gap.QuaySevenGame
import Connes.Phase3Gap.QuaySixGame
import Connes.Phase3Gap.QuayFiveGame
import Connes.Phase3Gap.ReefSpur
import Connes.Phase3Gap.ReefDrake
import Connes.Phase3Gap.ReefJet
import Connes.Phase3Gap.SilkSlim
import Connes.Phase3Gap.SilkFlat
import Connes.Phase3Gap.ReachLoom
import Connes.Phase3Gap.ReachFive
import Connes.Phase3Gap.SilkBundle
import Connes.Phase3Gap.ForkGames
import Connes.Phase3Wing.HeddleWing
import Connes.Phase3Wing.TwillResults
import Connes.Phase3Gap.TwillGame
import Connes.Phase3Gap.BayGame
import Connes.Phase3Gap.PointLoom
import Connes.Phase3Gap.EstuaryReader
import Connes.Phase3Gap.PointForce
import Connes.Phase3Wing.Halves
import Connes.Phase3Gap.SpokeReader
import Connes.Phase3Obstruction.HaloPick
import Connes.Phase3Obstruction.RayFinish
import Connes.Phase3Obstruction.CometTotal
import Connes.Phase3Obstruction.MercurySix
import Connes.Phase3Small.WeightedResults
import Connes.Phase3Small.RelayCode
import Connes.Phase3Small.SwitchRow
import Connes.Phase3Small.PeakGauge
import Connes.Phase3Small.QuillClosed
import Connes.Phase3Small.LarkClosed
import Connes.Phase3Small.FlintWeighted
import Connes.Phase3Small.PearlWeighted
import Connes.Phase3Small.StarClosed
import Connes.Phase3Small.Gull
import Connes.Phase3Small.BeamOld
import Connes.Phase3Small.Wren
import Connes.Phase3Small.Finch
import Connes.Phase3Small.Tern
import Connes.Phase3Small.TiltBound
import Connes.Phase3Gap.DeskGame
import Connes.Phase3Gap.RushReader
import Connes.Phase3Small.BeamBound
import Connes.Phase3Gap.FiveGame
import Connes.Phase3Wing.VeinBound
import Connes.Phase3Gap.FourGame
import Connes.Phase3Gap.HexGame
import Connes.Phase3Gap.SeptGame
import Connes.Phase3Gap.OctGame
import Connes.Phase3Gap.BraidFiveGame
import Connes.Phase3Gap.BraidSixGame
import Connes.Phase3Gap.BraidSevenGame
import Connes.Phase3Gap.BraidNineGame
import Connes.Phase3Gap.PineGame
import Connes.Phase3Gap.ElmGame
import Connes.Phase3Gap.OakGame
import Connes.Phase3Gap.AspenGame
import Connes.Phase3Gap.AshGame
import Connes.Phase3Gap.MapleGame
import Connes.Phase3Gap.CedarGame
import Connes.Phase3Gap.FirGame
import Connes.Phase3Gap.SpruceGame
import Connes.Phase3Weft.Exact
import Connes.Phase3Weft.Tables
import Connes.Phase3Gap.PointFlint
import Connes.Phase3Gap.PointTransport
import Connes.Phase3Small.SpurBound
import Connes.Phase3Gap.PointScore
import Connes.Phase3Gap.PointDelta
import Connes.Phase3Gap.FoldRows

/-! Explicit bounds at tolerance (1/2)^125, including the statement of each game. -/
namespace MIPStar.Connes.Phase3Gap.Fjord
open Phase3Small Tradeoff
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem gull : Duo.Result Gull.small 50 49 303 :=
  Phase3Wing.Ray.Games.gull_at (r:=125) (b:=53) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms gull

theorem wren : Duo.Result Wren.small 50 48 303 :=
  Phase3Wing.Ray.Games.wren_at (r:=125) (b:=53) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms wren

theorem finch : Duo.Result Finch.small 50 47 303 :=
  Phase3Wing.Ray.Games.finch_at (r:=125) (b:=53) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms finch

theorem tern : Duo.Result Tern.small 50 46 303 :=
  Phase3Wing.Ray.Games.tern_at (r:=125) (b:=53) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms tern

theorem kite : Duo.Result Kite.small 49 49 305 :=
  KiteSharp.sun_at (b:=55) (r:=125) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms kite

theorem plover : Duo.Result Plover.small 49 48 305 :=
  PloverSharp.sun_at (b:=55) (r:=125) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms plover

theorem murre : Duo.Result Murre.small 50 45 305 :=
  Murre.sun_at (b:=55) (r:=125) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms murre

theorem auk : Duo.Result Auk.small 48 48 305 :=
  Auk.sun_at (b:=55) (r:=125) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms auk

theorem falcon : Duo.Result Falcon.small 47 46 308 :=
  FalconFern.sun_at (b:=58) (r:=125) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms falcon

theorem heron : Duo.Result Heron.small 46 45 309 :=
  HeronFern.sun_at (b:=59) (r:=125) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms heron

theorem pipit : Duo.Result Pipit.small 45 45 308 :=
  Phase3Wing.Ray.Pipit.point_at (r:=125) (b:=58) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms pipit

theorem rook : Duo.Result Rook.small 45 44 308 :=
  Phase3Wing.Ray.Rook.point_at (r:=125) (b:=58) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms rook

theorem paper : Duo.Result Double.First.small 61 58 302 :=
  Osprey.paper_at (b:=52) (r:=125) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num [Crown.tiny]) (by norm_num)
#print axioms paper

theorem balanced : Duo.Result Shard.Borrow.small 58 58 338 :=
  Phase3Small.Weighted.balanced_of (b:=7) (r:=125) (SpokePrice.braidRows Shard.Base.valid) Phase3Obstruction.no125
#print axioms balanced

theorem saber : Duo.Result Shard.SaberCase.small 58 55 346 :=
  Phase3Small.Weighted.saber_of (b:=11) (r:=125) (SpokePrice.saberRows Saber.Balance.valid) Phase3Obstruction.no125
#print axioms saber

theorem trade : Duo.Result Tradeoff.Shard55.small 58 55 346 :=
  Phase3Small.Weighted.trade_of (b:=11) (r:=125) (SpokePrice.saberRows Saber.Balance.valid) Phase3Obstruction.no125
#print axioms trade

theorem half : Duo.Result Half.small 57 55 346 :=
  Phase3Small.Weighted.half_of (b:=11) (r:=125) (SpokePrice.saberRows Saber.Balance.valid) Phase3Obstruction.no125
#print axioms half

theorem foil : Duo.Result Foil.small 57 53 347 :=
  Phase3Small.Weighted.foil_of (b:=11) (r:=125) (SpokePrice.saberRows Saber.Balance.valid) Phase3Obstruction.no125
#print axioms foil

theorem knot : Duo.Result Knot.small 56 56 338 :=
  Phase3Small.Weighted.knot_of (b:=7) (r:=125) (SpokePrice.braidRows KnotPayload.valid) Phase3Obstruction.no125
#print axioms knot

theorem bend : Duo.Result Bend.small 52 55 346 :=
  Phase3Small.Weighted.bend_of (b:=11) (r:=125) (SpokePrice.saberRows BendPayload.valid) Phase3Obstruction.no125
#print axioms bend

theorem cord : Duo.Result Cord.small 54 55 339 :=
  Phase3Small.Weighted.cord_of (b:=7) (r:=125) (SpokePrice.braidRows CordPayload.valid) Phase3Obstruction.no125
#print axioms cord

theorem reed : Duo.Result Reed.small 54 53 339 :=
  Phase3Small.Weighted.reed_of (b:=7) (r:=125) (SpokePrice.braidRows ReedPayload.valid) Phase3Obstruction.no125
#print axioms reed

theorem flint : Duo.Result Flint.small 51 53 339 :=
  Flint.weighted_of (b:=7) (r:=125) (SpokePrice.braidRows FlintPayload.valid) Phase3Obstruction.no125
#print axioms flint

theorem pearl : Duo.Result Pearl.small 50 53 347 :=
  Pearl.weighted_of (b:=11) (r:=125) (SpokePrice.saberRows PearlPayload.valid) Phase3Obstruction.no125
#print axioms pearl

theorem star : Duo.Result Star.small 52 52 339 :=
  Star.weighted_of (b:=7) (r:=125) (SpokePrice.braidRows StarPayload.valid) Phase3Obstruction.no125
#print axioms star

theorem lark : Duo.Result Lark.small 50 51 303 :=
  Phase3Wing.Ray.Games.lark_at (r:=125) (b:=53) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms lark

theorem quill : Duo.Result Quill.small 50 50 303 :=
  Phase3Wing.Ray.Games.quill_at (r:=125) (b:=53) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms quill

theorem ten : Single.Result Single10.game 10 10 317 :=
  Silk.Single10_direct (i:=125) (b:=67) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125
#print axioms ten

theorem eleven : Single.Result Single11.game 11 11 294 :=
  Silk.Single11_fixed (i:=125) (b:=44) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms eleven

theorem thirteen : Single.Result Single13x8.game 13 8 317 :=
  Silk.Single13x8_direct (i:=125) (b:=67) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125
#print axioms thirteen

theorem fourteen : Single.Result Single14x8.game 14 8 294 :=
  Silk.Single14x8_fixed (i:=125) (b:=44) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms fourteen

theorem seventeen : Single.Result Single17x12.game 17 12 290 :=
  Silk.Single17x12_fixed (i:=125) (b:=40) (C:=66) FastFold.fixed (by norm_num) (by norm_num)
#print axioms seventeen

theorem wing : SingleRect.Result SingleWing.game 13 16 355 :=
  Phase3Wing.Heddle.routed_of (r:=125) Point.no125
#print axioms wing

theorem rectangle : Phase3Wing.RectResult BlockWing.Span.smaller 342 :=
  Phase3Wing.Twill.original_of (r:=125) Point.no125
#print axioms rectangle

theorem nest : Phase3Wing.Nest.Result Phase3Wing.Nest.game 370 :=
  Phase3Wing.Twill.nested_of (r:=125) Point.no125
#print axioms nest

theorem five : Five.Result Five.small 339 := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Five.reach_close (r:=125) (b:=19) v.base.nontrivial v.base.central hg Five.layout rfl rfl
    Five.routed (Point.rows Saber39x40.valid (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms five

theorem four : Bundle.Result Four.small 4 4 46 46 330 :=
  Four.direct (i:=125) (b:=80) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no125
#print axioms four

theorem woven : Bundle.Result Woven.small 4 4 43 43 330 :=
  Woven.direct (i:=125) (b:=80) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no125
#print axioms woven

theorem loom : Bundle.Result Loom.small 4 4 43 41 340 :=
  Loom.reach_at (i:=125) (z:=20) (Loom.glide (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms loom

theorem bay : Bundle.Result Bay.small 4 4 41 41 342 :=
  Bay.reach_at (i:=125) (z:=21) (Bay.fork_price (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms bay

theorem twill : Bundle.Result Twill.small 10 10 15 15 327 :=
  Twill.reach_at (i:=125) (z:=21) (Twill.fork_price (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms twill

theorem kestrel : Duo.Result Phase3Small.Kestrel.small 44 44 310 :=
  Phase3Wing.Ray.Kestrel.point_at (r:=125) (b:=60) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms kestrel

theorem jet : Bundle.Result Jet.small 4 4 40 40 344 :=
  Jet.reduced (i:=125) (z:=22) (Jet.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms jet

theorem drake : Bundle.Result Drake.small 4 4 40 39 344 :=
  Drake.reduced (i:=125) (z:=22) (Drake.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms drake

theorem spur : Bundle.Result Spur.small 4 4 39 39 344 :=
  Spur.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms spur

theorem merlin : Duo.Result Phase3Small.Merlin.small 44 43 310 :=
  Phase3Wing.Ray.Merlin.point_at (r:=125) (b:=60) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms merlin

theorem cygnet : Duo.Result Phase3Small.Cygnet.small 43 43 335 :=
  Phase3Small.Sail.point_at (r:=125) (b:=85) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms cygnet

theorem quayfive : Bundle.Result QuayFive.small 5 5 31 31 345 :=
  QuayFive.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms quayfive

theorem quaysix : Bundle.Result QuaySix.small 6 6 28 28 346 :=
  QuaySix.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms quaysix

theorem quayseven : Bundle.Result QuaySeven.small 7 7 25 25 346 :=
  QuaySeven.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms quayseven

theorem quayeight : Bundle.Result QuayEight.small 8 8 23 23 346 :=
  QuayEight.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms quayeight

theorem quaynine : Bundle.Result QuayNine.small 9 9 22 22 347 :=
  QuayNine.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms quaynine

theorem dockeleven : Bundle.Result DockEleven.small 11 11 14 14 329 :=
  DockEleven.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms dockeleven

theorem docktwelve : Bundle.Result DockTwelve.small 12 12 13 13 330 :=
  DockTwelve.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms docktwelve

theorem dockfourteen : Bundle.Result DockFourteen.small 14 14 12 12 330 :=
  DockFourteen.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms dockfourteen

theorem docksixteen : Bundle.Result DockSixteen.small 16 16 11 11 330 :=
  DockSixteen.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms docksixteen

theorem dockeighteen : Bundle.Result DockEighteen.small 18 18 10 10 331 :=
  DockEighteen.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms dockeighteen

theorem docktwentyfour : Bundle.Result DockTwentyFour.small 24 24 9 9 332 :=
  DockTwentyFour.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms docktwentyfour

theorem dockthirtytwo : Bundle.Result DockThirtyTwo.small 32 32 8 8 332 :=
  DockThirtyTwo.reduced (i:=125) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no125
#print axioms dockthirtytwo

theorem twine : Phase3Wing.Lace.Result Twine.Short.game 99 266 965 339 :=
  Phase3Wing.Lace.Short.point_of (r:=125) Point.no125
#print axioms twine

theorem taper : Phase3Wing.Lace.Result Taper.Line.game 98 263 954 342 :=
  Phase3Wing.Lace.Line.point_of (r:=125) Point.no125
#print axioms taper

theorem harp : Phase3Wing.Harp.Result Phase3Wing.Harp.game 98 60 262 950 342 :=
  Phase3Wing.Harp.point_of (r:=125) Point.no125
#print axioms harp

theorem binaryBalanced : Binary.Result Phase3Wing.Loom.balanced 110 110 349 :=
  Binary.balanced (r:=125) Point.no125
#print axioms binaryBalanced

theorem binaryNarrow : Binary.Result Phase3Wing.Loom.thin 61 159 349 :=
  Binary.narrow (r:=125) Point.no125
#print axioms binaryNarrow

theorem skiff : Duo.Result Phase3Small.Skiff.small 42 43 423 :=
  Phase3Small.Skiff.point_at (r:=125) (b:=173) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms skiff

theorem sloop : Duo.Result Phase3Small.Sloop.small 42 43 339 :=
  Phase3Small.Dory.point_at (r:=125) (b:=89) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms sloop

theorem plum : Phase3Wing.Plum.Result Phase3Wing.Plum.smaller 342 :=
  Phase3Wing.Plum.point_of (r:=125) Point.no125
#print axioms plum

theorem plumGrid : Phase3Wing.PlumGrid.Result Phase3Wing.PlumGrid.game 370 :=
  Phase3Wing.PlumGrid.point_of (r:=125) Point.no125
#print axioms plumGrid

theorem irisRoute : SingleRect.Result Phase3Wing.IrisRoute.game 13 15 355 :=
  Phase3Wing.IrisRoute.point_of (r:=125) Point.no125
#print axioms irisRoute

theorem iris : Phase3Wing.Iris.Result Phase3Wing.Iris.smaller 342 :=
  Phase3Wing.Iris.point_of (r:=125) Point.no125
#print axioms iris

theorem nacre : Phase3Wing.Harp.Result Phase3Wing.Nacre.game 97 60 260 943 342 :=
  Phase3Wing.Nacre.point_of (r:=125) Point.no125
#print axioms nacre

theorem silicaBalanced : FlintBinary.Result Phase3Wing.Silica.balanced 108 109 349 :=
  FlintBinary.balanced (r:=125) Point.no125
#print axioms silicaBalanced

theorem silicaNarrow : FlintBinary.Result Phase3Wing.Silica.thin 60 157 349 :=
  FlintBinary.narrow (r:=125) Point.no125
#print axioms silicaNarrow

theorem hex : Bundle.Result Hex.small 6 6 31 31 331 :=
  Hex.direct (i:=125) (b:=81) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no125
#print axioms hex

theorem sept : Bundle.Result Sept.small 7 7 28 28 332 :=
  Sept.direct (i:=125) (b:=82) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no125
#print axioms sept

theorem oct : Bundle.Result Oct.small 8 8 25 25 332 :=
  Oct.direct (i:=125) (b:=82) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no125
#print axioms oct

theorem braidfive : Bundle.Result BraidFive.small 5 5 40 40 308 :=
  BraidFive.fixed (i:=125) (b:=58) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee])
#print axioms braidfive

theorem braidsix : Bundle.Result BraidSix.small 6 6 31 31 309 :=
  BraidSix.fixed (i:=125) (b:=59) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee])
#print axioms braidsix

theorem braidseven : Bundle.Result BraidSeven.small 7 7 28 28 309 :=
  BraidSeven.fixed (i:=125) (b:=59) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee])
#print axioms braidseven

theorem braidnine : Bundle.Result BraidNine.small 9 9 25 25 310 :=
  BraidNine.fixed (i:=125) (b:=60) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee])
#print axioms braidnine

theorem pine : Bundle.Result Pine.small 14 14 13 13 295 :=
  Pine.fixed (i:=125) (b:=45) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms pine

theorem elm : Bundle.Result Elm.small 20 20 10 10 319 :=
  Elm.direct (i:=125) (b:=69) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125
#print axioms elm

theorem oak : Bundle.Result Oak.small 40 40 7 7 321 :=
  Oak.direct (i:=125) (b:=71) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125
#print axioms oak

theorem aspen : Bundle.Result Aspen.small 22 22 10 10 296 :=
  Aspen.fixed (i:=125) (b:=46) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms aspen

theorem ash : Bundle.Result Ash.small 42 41 7 7 298 :=
  Ash.fixed (i:=125) (b:=48) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms ash

theorem maple : Bundle.Result Maple.small 23 16 13 13 291 :=
  Silk.Maple_fixed (i:=125) (b:=41) (C:=66) FastFold.fixed (by norm_num) (by norm_num)
#print axioms maple

theorem cedar : Bundle.Result Cedar.small 34 23 10 10 292 :=
  Silk.Cedar_fixed (i:=125) (b:=42) (C:=66) FastFold.fixed (by norm_num) (by norm_num)
#print axioms cedar

theorem fir : Bundle.Result Fir.small 67 45 7 7 294 :=
  Silk.Fir_fixed (i:=125) (b:=44) (C:=66) FastFold.fixed (by norm_num) (by norm_num)
#print axioms fir

theorem spruce : Bundle.Result Spruce.small 18 11 13 13 295 :=
  Silk.Spruce_fixed (i:=125) (b:=45) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms spruce

theorem plainFold : Phase3Weft.Result Fold65.table.game 65 45 238 272 :=
  Phase3Weft.fixed_fold_at (r:=125) (w:=22) (C:=66) FastFold.fixed (by norm_num) (by norm_num)
#print axioms plainFold

theorem plainBraid : Phase3Weft.Result Braid.Frame.table.game 51 31 165 276 :=
  Phase3Weft.fixed_braid_at (r:=125) (w:=26) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms plainBraid

theorem plainSaber : Phase3Weft.Result Saber.table.game 50 29 158 299 :=
  Phase3Weft.point_saber_at (w:=49) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125
#print axioms plainSaber

theorem plainEqual : Phase3Weft.Result Weft.Equal.board.game 41 41 164 278 :=
  Phase3Weft.fixed_equal_at (r:=125) (w:=28) (C:=315) CruxZephyr.sharp (by norm_num) (by norm_num)
#print axioms plainEqual

theorem plainLeft : Phase3Weft.Result Saber39x40.board.game 39 40 157 301 :=
  Phase3Weft.point_smallerLeft_at (w:=51) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125
#print axioms plainLeft

theorem plainRight : Phase3Weft.Result Saber.Balance.board.game 40 39 157 301 :=
  Phase3Weft.point_smallerRight_at (w:=51) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no125
#print axioms plainRight

end MIPStar.Connes.Phase3Gap.Fjord

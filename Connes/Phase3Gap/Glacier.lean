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
import Connes.Phase3Wing.RayCygnet
import Connes.Phase3Wing.RayMerlin
import Connes.Phase3Gap.SunDesk
import Connes.Phase3Gap.ReefSpur
import Connes.Phase3Gap.ReefDrake
import Connes.Phase3Gap.ReefJet
import Connes.Phase3Wing.RayKestrel
import Connes.Phase3Wing.RayGames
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
import Connes.Phase3Wing.RayRook
import Connes.Phase3Wing.RayPipit
import Connes.Phase3Gap.SunHeronFern
import Connes.Phase3Gap.SunFalconFern
import Connes.Phase3Gap.SunAuk
import Connes.Phase3Gap.SunMurre
import Connes.Phase3Gap.SunPloverSharp
import Connes.Phase3Gap.SunKiteSharp
import Connes.Phase3Gap.PointLoom
import Connes.Phase3Gap.EstuaryReader
import Connes.Phase3Gap.PointHalf
import Connes.Phase3Gap.SpokePrice
import Connes.Phase3Obstruction.RayResult
import Connes.Phase3Small.WeightedResults
import Connes.Phase3Small.Alternate
import Connes.Phase3Small.FlintWeighted
import Connes.Phase3Small.PearlWeighted
import Connes.Phase3Small.StarClosed
import Connes.Phase3Small.LarkClosed
import Connes.Phase3Small.QuillClosed
import Connes.Phase3Small.GullClosed
import Connes.Phase3Small.WrenClosed
import Connes.Phase3Small.FinchClosed
import Connes.Phase3Small.TernClosed
import Connes.Phase3Gap.DeskPaper
import Connes.Phase3Small.BeamGames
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
import Connes.Phase3Weft.RadiusCosts
import Connes.Phase3Gap.PointRay
import Connes.Phase3Gap.PointGames
import Connes.Phase3Gap.PointScore
import Connes.Phase3Gap.GraniteReader
import Connes.Phase3Gap.FoldTerms

/-! Explicit bounds at tolerance (1/2)^126, including the statement of each game. -/
namespace MIPStar.Connes.Phase3Gap.Glacier
open Phase3Small Tradeoff
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem gull : Duo.Result Gull.small 50 49 310 :=
  Phase3Wing.Ray.Games.gull_of (r:=126) (b:=58) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms gull

theorem wren : Duo.Result Wren.small 50 48 310 :=
  Phase3Wing.Ray.Games.wren_of (r:=126) (b:=58) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms wren

theorem finch : Duo.Result Finch.small 50 47 310 :=
  Phase3Wing.Ray.Games.finch_of (r:=126) (b:=58) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms finch

theorem tern : Duo.Result Tern.small 50 46 310 :=
  Phase3Wing.Ray.Games.tern_of (r:=126) (b:=58) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms tern

theorem kite : Duo.Result Kite.small 49 49 313 :=
  KiteSharp.sun_of (b:=61) (r:=126) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms kite

theorem plover : Duo.Result Plover.small 49 48 313 :=
  PloverSharp.sun_of (b:=61) (r:=126) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms plover

theorem murre : Duo.Result Murre.small 50 45 313 :=
  Murre.sun_of (b:=61) (r:=126) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms murre

theorem auk : Duo.Result Auk.small 48 48 313 :=
  Auk.sun_of (b:=61) (r:=126) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms auk

theorem falcon : Duo.Result Falcon.small 47 46 316 :=
  FalconFern.sun_of (b:=64) (r:=126) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms falcon

theorem heron : Duo.Result Heron.small 46 45 316 :=
  HeronFern.sun_of (b:=64) (r:=126) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms heron

theorem pipit : Duo.Result Pipit.small 45 45 316 :=
  Phase3Wing.Ray.Pipit.point_of (r:=126) (b:=64) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms pipit

theorem rook : Duo.Result Rook.small 45 44 316 :=
  Phase3Wing.Ray.Rook.point_of (r:=126) (b:=64) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms rook

theorem paper : Duo.Result Double.First.small 61 58 310 :=
  DPrice.BoardD.sun_of (b:=58) (r:=126) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms paper

theorem balanced : Duo.Result Shard.Borrow.small 58 58 340 :=
  Phase3Small.Weighted.balanced_of (b:=7) (r:=126) (SpokePrice.braidRows Shard.Base.valid) Phase3Obstruction.no126
#print axioms balanced

theorem saber : Duo.Result Shard.SaberCase.small 58 55 348 :=
  Phase3Small.Weighted.saber_of (b:=11) (r:=126) (SpokePrice.saberRows Saber.Balance.valid) Phase3Obstruction.no126
#print axioms saber

theorem trade : Duo.Result Tradeoff.Shard55.small 58 55 348 :=
  Phase3Small.Weighted.trade_of (b:=11) (r:=126) (SpokePrice.saberRows Saber.Balance.valid) Phase3Obstruction.no126
#print axioms trade

theorem half : Duo.Result Half.small 57 55 348 :=
  Phase3Small.Weighted.half_of (b:=11) (r:=126) (SpokePrice.saberRows Saber.Balance.valid) Phase3Obstruction.no126
#print axioms half

theorem foil : Duo.Result Foil.small 57 53 349 :=
  Phase3Small.Weighted.foil_of (b:=11) (r:=126) (SpokePrice.saberRows Saber.Balance.valid) Phase3Obstruction.no126
#print axioms foil

theorem knot : Duo.Result Knot.small 56 56 340 :=
  Phase3Small.Weighted.knot_of (b:=7) (r:=126) (SpokePrice.braidRows KnotPayload.valid) Phase3Obstruction.no126
#print axioms knot

theorem bend : Duo.Result Bend.small 52 55 348 :=
  Phase3Small.Weighted.bend_of (b:=11) (r:=126) (SpokePrice.saberRows BendPayload.valid) Phase3Obstruction.no126
#print axioms bend

theorem cord : Duo.Result Cord.small 54 55 341 :=
  Phase3Small.Weighted.cord_of (b:=7) (r:=126) (SpokePrice.braidRows CordPayload.valid) Phase3Obstruction.no126
#print axioms cord

theorem reed : Duo.Result Reed.small 54 53 341 :=
  Phase3Small.Weighted.reed_of (b:=7) (r:=126) (SpokePrice.braidRows ReedPayload.valid) Phase3Obstruction.no126
#print axioms reed

theorem flint : Duo.Result Flint.small 51 53 341 :=
  Flint.weighted_of (b:=7) (r:=126) (SpokePrice.braidRows FlintPayload.valid) Phase3Obstruction.no126
#print axioms flint

theorem pearl : Duo.Result Pearl.small 50 53 349 :=
  Pearl.weighted_of (b:=11) (r:=126) (SpokePrice.saberRows PearlPayload.valid) Phase3Obstruction.no126
#print axioms pearl

theorem star : Duo.Result Star.small 52 52 341 :=
  Star.weighted_of (b:=7) (r:=126) (SpokePrice.braidRows StarPayload.valid) Phase3Obstruction.no126
#print axioms star

theorem lark : Duo.Result Lark.small 50 51 310 :=
  Phase3Wing.Ray.Games.lark_of (r:=126) (b:=58) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms lark

theorem quill : Duo.Result Quill.small 50 50 310 :=
  Phase3Wing.Ray.Games.quill_of (r:=126) (b:=58) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms quill

theorem ten : Single.Result Single10.game 10 10 319 :=
  Silk.Single10_direct (i:=126) (b:=67) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no126
#print axioms ten

theorem eleven : Single.Result Single11.game 11 11 302 :=
  Silk.Single11_direct (i:=126) (b:=50) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms eleven

theorem thirteen : Single.Result Single13x8.game 13 8 319 :=
  Silk.Single13x8_direct (i:=126) (b:=67) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no126
#print axioms thirteen

theorem fourteen : Single.Result Single14x8.game 14 8 302 :=
  Silk.Single14x8_direct (i:=126) (b:=50) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms fourteen

theorem seventeen : Single.Result Single17x12.game 17 12 297 :=
  Silk.Single17x12_direct (i:=126) (b:=45) (C:=292) FastFold.sharp (by norm_num) (by norm_num) Point.no126
#print axioms seventeen

theorem wing : SingleRect.Result SingleWing.game 13 16 357 :=
  Phase3Wing.Heddle.routed_of (r:=126) Point.no126
#print axioms wing

theorem rectangle : Phase3Wing.RectResult BlockWing.Span.smaller 344 :=
  Phase3Wing.Twill.original_of (r:=126) Point.no126
#print axioms rectangle

theorem nest : Phase3Wing.Nest.Result Phase3Wing.Nest.game 372 :=
  Phase3Wing.Twill.nested_of (r:=126) Point.no126
#print axioms nest

theorem five : Five.Result Five.small 341 := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Five.reach_close (r:=126) (b:=19) v.base.nontrivial v.base.central hg Five.layout rfl rfl
    Five.routed (Point.rows Saber39x40.valid (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms five

theorem four : Bundle.Result Four.small 4 4 46 46 332 :=
  Four.direct (i:=126) (b:=80) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms four

theorem woven : Bundle.Result Woven.small 4 4 43 43 332 :=
  Woven.direct (i:=126) (b:=80) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms woven

theorem loom : Bundle.Result Loom.small 4 4 43 41 342 :=
  Loom.reach_at (i:=126) (z:=20) (Loom.glide (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms loom

theorem bay : Bundle.Result Bay.small 4 4 41 41 344 :=
  Bay.reach_at (i:=126) (z:=21) (Bay.fork_price (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms bay

theorem twill : Bundle.Result Twill.small 10 10 15 15 329 :=
  Twill.reach_at (i:=126) (z:=21) (Twill.fork_price (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms twill

theorem kestrel : Duo.Result Phase3Small.Kestrel.small 44 44 317 :=
  Phase3Wing.Ray.Kestrel.point_of (r:=126) (b:=65) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms kestrel

theorem jet : Bundle.Result Jet.small 4 4 40 40 346 :=
  Jet.reduced (i:=126) (z:=22) (Jet.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms jet

theorem drake : Bundle.Result Drake.small 4 4 40 39 346 :=
  Drake.reduced (i:=126) (z:=22) (Drake.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms drake

theorem spur : Bundle.Result Spur.small 4 4 39 39 346 :=
  Spur.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms spur

theorem merlin : Duo.Result Phase3Small.Merlin.small 44 43 317 :=
  Phase3Wing.Ray.Merlin.point_of (r:=126) (b:=65) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms merlin

theorem cygnet : Duo.Result Phase3Small.Cygnet.small 43 43 374 :=
  Phase3Wing.Ray.Cygnet.point_of (r:=126) (b:=122) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms cygnet

theorem quayfive : Bundle.Result QuayFive.small 5 5 31 31 347 :=
  QuayFive.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms quayfive

theorem quaysix : Bundle.Result QuaySix.small 6 6 28 28 348 :=
  QuaySix.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms quaysix

theorem quayseven : Bundle.Result QuaySeven.small 7 7 25 25 348 :=
  QuaySeven.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms quayseven

theorem quayeight : Bundle.Result QuayEight.small 8 8 23 23 348 :=
  QuayEight.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms quayeight

theorem quaynine : Bundle.Result QuayNine.small 9 9 22 22 349 :=
  QuayNine.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms quaynine

theorem dockeleven : Bundle.Result DockEleven.small 11 11 14 14 331 :=
  DockEleven.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms dockeleven

theorem docktwelve : Bundle.Result DockTwelve.small 12 12 13 13 332 :=
  DockTwelve.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms docktwelve

theorem dockfourteen : Bundle.Result DockFourteen.small 14 14 12 12 332 :=
  DockFourteen.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms dockfourteen

theorem docksixteen : Bundle.Result DockSixteen.small 16 16 11 11 332 :=
  DockSixteen.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms docksixteen

theorem dockeighteen : Bundle.Result DockEighteen.small 18 18 10 10 333 :=
  DockEighteen.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms dockeighteen

theorem docktwentyfour : Bundle.Result DockTwentyFour.small 24 24 9 9 334 :=
  DockTwentyFour.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms docktwentyfour

theorem dockthirtytwo : Bundle.Result DockThirtyTwo.small 32 32 8 8 334 :=
  DockThirtyTwo.reduced (i:=126) (z:=22) (Spur.shield (C:=834098) Estuary.sharp (by norm_num)) Point.no126
#print axioms dockthirtytwo

theorem twine : Phase3Wing.Lace.Result Twine.Short.game 99 266 965 341 :=
  Phase3Wing.Lace.Short.point_of (r:=126) Point.no126
#print axioms twine

theorem taper : Phase3Wing.Lace.Result Taper.Line.game 98 263 954 344 :=
  Phase3Wing.Lace.Line.point_of (r:=126) Point.no126
#print axioms taper

theorem harp : Phase3Wing.Harp.Result Phase3Wing.Harp.game 98 60 262 950 344 :=
  Phase3Wing.Harp.point_of (r:=126) Point.no126
#print axioms harp

theorem binaryBalanced : Binary.Result Phase3Wing.Loom.balanced 110 110 351 :=
  Binary.balanced (r:=126) Point.no126
#print axioms binaryBalanced

theorem binaryNarrow : Binary.Result Phase3Wing.Loom.thin 61 159 351 :=
  Binary.narrow (r:=126) Point.no126
#print axioms binaryNarrow

theorem hex : Bundle.Result Hex.small 6 6 31 31 333 :=
  Hex.direct (i:=126) (b:=81) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms hex

theorem sept : Bundle.Result Sept.small 7 7 28 28 334 :=
  Sept.direct (i:=126) (b:=82) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms sept

theorem oct : Bundle.Result Oct.small 8 8 25 25 334 :=
  Oct.direct (i:=126) (b:=82) (C:=834098) Estuary.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms oct

theorem braidfive : Bundle.Result BraidFive.small 5 5 40 40 316 :=
  BraidFive.direct (i:=126) (b:=64) (C:=2397) Granite.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms braidfive

theorem braidsix : Bundle.Result BraidSix.small 6 6 31 31 316 :=
  BraidSix.direct (i:=126) (b:=64) (C:=2397) Granite.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms braidsix

theorem braidseven : Bundle.Result BraidSeven.small 7 7 28 28 317 :=
  BraidSeven.direct (i:=126) (b:=65) (C:=2397) Granite.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms braidseven

theorem braidnine : Bundle.Result BraidNine.small 9 9 25 25 318 :=
  BraidNine.direct (i:=126) (b:=66) (C:=2397) Granite.sharp (by norm_num) (by norm_num [Phase3Wing.Heddle.Bundle.fee]) Point.no126
#print axioms braidnine

theorem pine : Bundle.Result Pine.small 14 14 13 13 303 :=
  Pine.direct (i:=126) (b:=51) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms pine

theorem elm : Bundle.Result Elm.small 20 20 10 10 321 :=
  Elm.direct (i:=126) (b:=69) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no126
#print axioms elm

theorem oak : Bundle.Result Oak.small 40 40 7 7 323 :=
  Oak.direct (i:=126) (b:=71) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no126
#print axioms oak

theorem aspen : Bundle.Result Aspen.small 22 22 10 10 304 :=
  Aspen.direct (i:=126) (b:=52) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms aspen

theorem ash : Bundle.Result Ash.small 42 41 7 7 306 :=
  Ash.direct (i:=126) (b:=54) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms ash

theorem maple : Bundle.Result Maple.small 23 16 13 13 297 :=
  Silk.Maple_direct (i:=126) (b:=45) (C:=292) FastFold.sharp (by norm_num) (by norm_num) Point.no126
#print axioms maple

theorem cedar : Bundle.Result Cedar.small 34 23 10 10 299 :=
  Silk.Cedar_direct (i:=126) (b:=47) (C:=292) FastFold.sharp (by norm_num) (by norm_num) Point.no126
#print axioms cedar

theorem fir : Bundle.Result Fir.small 67 45 7 7 300 :=
  Silk.Fir_direct (i:=126) (b:=48) (C:=292) FastFold.sharp (by norm_num) (by norm_num) Point.no126
#print axioms fir

theorem spruce : Bundle.Result Spruce.small 18 11 13 13 303 :=
  Silk.Spruce_direct (i:=126) (b:=51) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms spruce

theorem plainFold : Phase3Weft.Result Fold65.table.game 65 45 238 279 :=
  Phase3Weft.point_fold_at (w:=27) (C:=292) FastFold.sharp (by norm_num) (by norm_num) Point.no126
#print axioms plainFold

theorem plainBraid : Phase3Weft.Result Braid.Frame.table.game 51 31 165 284 :=
  Phase3Weft.point_braid_at (w:=32) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms plainBraid

theorem plainSaber : Phase3Weft.Result Saber.table.game 50 29 158 301 :=
  Phase3Weft.point_saber_at (w:=49) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no126
#print axioms plainSaber

theorem plainEqual : Phase3Weft.Result Weft.Equal.board.game 41 41 164 286 :=
  Phase3Weft.point_equal_at (w:=34) (C:=2397) Granite.sharp (by norm_num) (by norm_num) Point.no126
#print axioms plainEqual

theorem plainLeft : Phase3Weft.Result Saber39x40.board.game 39 40 157 303 :=
  Phase3Weft.point_smallerLeft_at (w:=51) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no126
#print axioms plainLeft

theorem plainRight : Phase3Weft.Result Saber.Balance.board.game 40 39 157 303 :=
  Phase3Weft.point_smallerRight_at (w:=51) (C:=834098) Estuary.sharp (by norm_num) (by norm_num) Point.no126
#print axioms plainRight

end MIPStar.Connes.Phase3Gap.Glacier

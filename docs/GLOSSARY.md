# Glossary of codenames

Paths are relative to the repo root. Names in Lean have the prefix `MIPStar.Connes.` unless they start `MIPStar.GapFormal`/`LowerBd`.
"b" means the theorem states finite-dimensional value `qValue ≤ 1 − 2^−b` (`tiny b = (1/2)^b`, `Connes/CrownTuned.lean`) with `coValue = 1`, unless the row says otherwise. Derived from the Lean statements and result-type definitions. Entries marked unknown could not be determined from the sources.

"Perfect" in the tables below is shorthand for: the theorem states `coValue = 1`, that is, the supremum over commuting-operator strategies is 1. By `Attain.perfect_realization` the supremum is then attained. Rows marked "not perfect" have `coValue < 1` and are not counted among the results of this repository.

## 0. Result types (how to read the theorem arguments)

| Name | File | Meaning of arguments |
|---|---|---|
| `Duo.Result A x y p` | Connes/DuoComplete.lean | 3 × 3 questions, answers x × y, 9 weights, coValue 1, qValue ≤ 1 − 2^−p, and 3 × 3 is minimal for any perfect separation |
| `Single.Result G QA QB b` | Connes/Tradeoff/Single.lean | QA × QB questions, 16 × 16 answers, QA·QB weights, coValue 1, b |
| `SingleRect.Result G QA QB b` | Connes/Tradeoff/SingleRect.lean | QA × QB questions, 16 × 8 answers, QA·QB weights, coValue 1, b |
| `Bundle.Result u q r l t i` | Connes/Phase3Gap/BundleSound.lean | q × r questions, l × t answers, q·r weights, coValue 1, b = i |
| `Five.Result a b` | Deprecated/Connes/Phase3Gap/FiveSoundBase.lean | fixed 5 × 5 questions, 34 × 34 answers, 25 weights, b |
| `Phase3Weft.Result g x y w p` | Connes/Phase3Weft/Scoring.lean | x × y questions, 4 × 4 answers, w unit weights, coValue 1, b = p |
| `Phase3Wing.RectResult G p` | Connes/Phase3Wing/Scores.lean | fixed 49 × 61 questions, 4 × 2 answers, 185 weights, b = p |
| `Phase3Wing.Nest.Result g p` | Connes/Phase3Wing/NestResult.lean | fixed 4 × 4 questions, 55 × 32 answers, 16 weights, b = p |
| `Phase3Wing.PlumGrid.Result g p` | Deprecated/Connes/Phase3Wing/PlumGrid.lean | fixed 4 × 4 questions, 54 × 31 answers, 16 weights, b = p |
| `Phase3Wing.Plum.Result g b` | Deprecated/Connes/Phase3Wing/Plum.lean | fixed 49 × 60 questions, 4 × 2 answers, 183 unit weights, 942 wins, b |
| `Phase3Wing.Iris.Result g b` | Deprecated/Connes/Phase3Wing/Iris.lean | fixed 49 × 60 questions, 4 × 2 answers, 184 unit weights, 948 wins, b |
| `Phase3Wing.Lace.Result g x n w p` | Deprecated/Connes/Phase3Wing/LaceBound.lean | x × 61 questions, 3 × 2 answers, n unit weights, w wins, b = p |
| `Phase3Wing.Harp.Result g x y n w p` | Connes/Phase3Wing/Harp.lean | x × y questions, 3 × 2 answers, n unit weights, w wins, b = p |
| `Binary.Result g x y b` | Deprecated/Connes/Phase3Gap/BinaryBase.lean | x × y questions, 2 × 2 answers; NOT perfect: coValue = 3097/3262, qValue ≤ coValue − 2^−b |
| `FlintBinary.Result g x y b` | Connes/Phase3Gap/FlintBinary.lean | as Binary.Result but coValue = 3059/3222 |
| `Phase3Wing.Loom.Result` / `Phase3Wing.Silica.Result` | Deprecated/Connes/Phase3Wing/Loom.lean, Connes/Phase3Wing/Silica.lean | sharper-coefficient originals of the two binary types (gap 2367·2^−b/163100 and 13·2^−b/895) |

## 1. Games

### 1a. Headline games (Check.lean, CheckTradeoff.lean)

| Game / theorem | File | Questions | Answers | b | Description |
|---|---|---|---|---:|---|
| `Double.First.small` (game D), `Double.First.closed : Duo.Result small 61 58 590` | Connes/DoubleGames.lean | 3 × 3 | 61 × 58 | 590 | Main game: nine uniform question pairs; paper exponent, via `Hinge.Flux.no` |
| `Double.First.uniform` | Connes/DoubleGames.lean | | | | Every question pair of game D has weight 1 |
| `Clip57.game` (game C), `Clip57.separation`, `.commuting`, `.sizes` | Connes/Clip57.lean | 150 × 86 | 3 × 2 | 1235 | Companion game: ternary scheme on Cove57; ≤ 424 weights (evaluated: 424, 1,546 wins) |
| `Tradeoff.Shard55.closed` (`Shard55.small`) | Connes/Tradeoff/Shard55.lean | 3 × 3 | 58 × 55 | 620 | Appendix B alternative 3 × 3 game (Duo.Result) |
| `Tradeoff.Single10.closed` | Connes/Tradeoff/Single10.lean | 10 × 10 | 16 × 16 | 591 | Appendix B single-square game |
| `Tradeoff.Single11.closed` | Connes/Tradeoff/Single11.lean | 11 × 11 | 16 × 16 | 541 | Appendix B |
| `Tradeoff.Single13x8.closed` | Connes/Tradeoff/Single13x8.lean | 13 × 8 | 16 × 16 | 579 | Appendix B |
| `Tradeoff.Single14x8.closed` | Connes/Tradeoff/Single14x8.lean | 14 × 8 | 16 × 16 | 529 | Appendix B |
| `Tradeoff.Single17x12.closed` | Connes/Tradeoff/Single17x12.lean | 17 × 12 | 16 × 16 | 492 | Appendix B |
| `Tradeoff.SingleWing.closed` | Connes/Tradeoff/SingleWing.lean | 13 × 16 | 16 × 8 | 796 | Appendix B rectangular routing (SingleRect.Result) |

### 1b. Superseded `Carry` bounds (Deprecated/CheckCarry.lean; built only by `lake build Deprecated`)

| Theorem | File | Questions | Answers | b |
|---|---|---|---|---:|
| `Carry.paper` | Deprecated/Connes/CarryGames.lean | 3 × 3 | 61 × 58 | 562 |
| `Carry.other` | Deprecated/Connes/CarryTrade.lean | 3 × 3 | 58 × 55 | 612 |
| `Carry.ten` / `eleven` | Deprecated/Connes/CarryTrade.lean | 10 × 10 / 11 × 11 | 16 × 16 | 583 / 533 |
| `Carry.thirteen` / `fourteen` / `seventeen` | Deprecated/Connes/CarryTrade.lean | 13 × 8 / 14 × 8 / 17 × 12 | 16 × 16 | 571 / 521 / 484 |
| `Carry.singleWing` | Deprecated/Connes/CarryTrade.lean | 13 × 16 | 16 × 8 | 788 |

### 1c. `Phase3Gap.Fjord`: the ten kept theorems (`paper`, `trade`, `ten`, `eleven`, `thirteen`, `fourteen`, `seventeen`, `wing`, `nacre`, `silicaBalanced`) are in Connes/Phase3Gap/Fjord.lean (CheckFrontier.lean); the other 85 in Deprecated/Connes/Phase3Gap/Fjord.lean (Deprecated/CheckFrontierAll.lean), tolerance 2^−125

The `via` column names the obstruction/estimate the proof cites (see section 2). The game constant in column 2 is defined in `Connes/Phase3Small/<Name>.lean` (bird names), `Connes/Phase3Gap/<Name>Game.lean` (Bundle games), `Connes/Tradeoff/` (Single*), `Connes/Phase3Wing/` (Wing games).

| Theorem | Game | Result type | Questions | Answers | b | Notes |
|---|---|---|---|---|---:|---|
| `gull` | `Gull.small` | `Duo.Result` | 3 × 3 | 50 × 49 | 303 | perfect; via CruxZephyr.sharp |
| `wren` | `Wren.small` | `Duo.Result` | 3 × 3 | 50 × 48 | 303 | perfect; via CruxZephyr.sharp |
| `finch` | `Finch.small` | `Duo.Result` | 3 × 3 | 50 × 47 | 303 | perfect; via CruxZephyr.sharp |
| `tern` | `Tern.small` | `Duo.Result` | 3 × 3 | 50 × 46 | 303 | perfect; via CruxZephyr.sharp |
| `kite` | `Kite.small` | `Duo.Result` | 3 × 3 | 49 × 49 | 305 | perfect; via CruxZephyr.sharp |
| `plover` | `Plover.small` | `Duo.Result` | 3 × 3 | 49 × 48 | 305 | perfect; via CruxZephyr.sharp |
| `murre` | `Murre.small` | `Duo.Result` | 3 × 3 | 50 × 45 | 305 | perfect; via CruxZephyr.sharp |
| `auk` | `Auk.small` | `Duo.Result` | 3 × 3 | 48 × 48 | 305 | perfect; via CruxZephyr.sharp |
| `falcon` | `Falcon.small` | `Duo.Result` | 3 × 3 | 47 × 46 | 308 | perfect; via CruxZephyr.sharp |
| `heron` | `Heron.small` | `Duo.Result` | 3 × 3 | 46 × 45 | 309 | perfect; via CruxZephyr.sharp |
| `pipit` | `Pipit.small` | `Duo.Result` | 3 × 3 | 45 × 45 | 308 | perfect; via CruxZephyr.sharp |
| `rook` | `Rook.small` | `Duo.Result` | 3 × 3 | 45 × 44 | 308 | perfect; via CruxZephyr.sharp |
| `paper` | `Double.First.small` | `Duo.Result` | 3 × 3 | 61 × 58 | 302 | perfect; via CruxZephyr.sharp |
| `balanced` | `Shard.Borrow.small` | `Duo.Result` | 3 × 3 | 58 × 58 | 338 | perfect; via Phase3Obstruction.no125 |
| `saber` | `Shard.SaberCase.small` | `Duo.Result` | 3 × 3 | 58 × 55 | 346 | perfect; via Phase3Obstruction.no125 |
| `trade` | `Tradeoff.Shard55.small` | `Duo.Result` | 3 × 3 | 58 × 55 | 346 | perfect; via Phase3Obstruction.no125 |
| `half` | `Half.small` | `Duo.Result` | 3 × 3 | 57 × 55 | 346 | perfect; via Phase3Obstruction.no125 |
| `foil` | `Foil.small` | `Duo.Result` | 3 × 3 | 57 × 53 | 347 | perfect; via Phase3Obstruction.no125 |
| `knot` | `Knot.small` | `Duo.Result` | 3 × 3 | 56 × 56 | 338 | perfect; via Phase3Obstruction.no125 |
| `bend` | `Bend.small` | `Duo.Result` | 3 × 3 | 52 × 55 | 346 | perfect; via Phase3Obstruction.no125 |
| `cord` | `Cord.small` | `Duo.Result` | 3 × 3 | 54 × 55 | 339 | perfect; via Phase3Obstruction.no125 |
| `reed` | `Reed.small` | `Duo.Result` | 3 × 3 | 54 × 53 | 339 | perfect; via Phase3Obstruction.no125 |
| `flint` | `Flint.small` | `Duo.Result` | 3 × 3 | 51 × 53 | 339 | perfect; via Phase3Obstruction.no125 |
| `pearl` | `Pearl.small` | `Duo.Result` | 3 × 3 | 50 × 53 | 347 | perfect; via Phase3Obstruction.no125 |
| `star` | `Star.small` | `Duo.Result` | 3 × 3 | 52 × 52 | 339 | perfect; via Phase3Obstruction.no125 |
| `lark` | `Lark.small` | `Duo.Result` | 3 × 3 | 50 × 51 | 303 | perfect; via CruxZephyr.sharp |
| `quill` | `Quill.small` | `Duo.Result` | 3 × 3 | 50 × 50 | 303 | perfect; via CruxZephyr.sharp |
| `ten` | `Single10.game` | `Single.Result` | 10 × 10 | 16 × 16 | 317 | perfect; via Estuary.sharp, Point.no125 |
| `eleven` | `Single11.game` | `Single.Result` | 11 × 11 | 16 × 16 | 294 | perfect; via CruxZephyr.sharp |
| `thirteen` | `Single13x8.game` | `Single.Result` | 13 × 8 | 16 × 16 | 317 | perfect; via Estuary.sharp, Point.no125 |
| `fourteen` | `Single14x8.game` | `Single.Result` | 14 × 8 | 16 × 16 | 294 | perfect; via CruxZephyr.sharp |
| `seventeen` | `Single17x12.game` | `Single.Result` | 17 × 12 | 16 × 16 | 290 | perfect; via FastFold.fixed |
| `wing` | `SingleWing.game` | `SingleRect.Result` | 13 × 16 | 16 × 8 | 355 | perfect; via Point.no125 |
| `rectangle` | `BlockWing.Span.smaller` | `Phase3Wing.RectResult` | 49 × 61 | 4 × 2 | 342 | perfect, 185 weights; via Point.no125 |
| `nest` | `Phase3Wing.Nest.game` | `Phase3Wing.Nest.Result` | 4 × 4 | 55 × 32 | 370 | perfect; via Point.no125 |
| `five` | `Five.small` | `Five.Result` | 5 × 5 | 34 × 34 | 339 | perfect; via Estuary.sharp, Point.no125 |
| `four` | `Four.small` | `Bundle.Result` | 4 × 4 | 46 × 46 | 330 | perfect; via Estuary.sharp, Point.no125 |
| `woven` | `Woven.small` | `Bundle.Result` | 4 × 4 | 43 × 43 | 330 | perfect; via Estuary.sharp, Point.no125 |
| `loom` | `Loom.small` | `Bundle.Result` | 4 × 4 | 43 × 41 | 340 | perfect; via Estuary.sharp, Point.no125 |
| `bay` | `Bay.small` | `Bundle.Result` | 4 × 4 | 41 × 41 | 342 | perfect; via Estuary.sharp, Point.no125 |
| `twill` | `Twill.small` | `Bundle.Result` | 10 × 10 | 15 × 15 | 327 | perfect; via Estuary.sharp, Point.no125 |
| `kestrel` | `Phase3Small.Kestrel.small` | `Duo.Result` | 3 × 3 | 44 × 44 | 310 | perfect; via CruxZephyr.sharp |
| `jet` | `Jet.small` | `Bundle.Result` | 4 × 4 | 40 × 40 | 344 | perfect; via Estuary.sharp, Point.no125 |
| `drake` | `Drake.small` | `Bundle.Result` | 4 × 4 | 40 × 39 | 344 | perfect; via Estuary.sharp, Point.no125 |
| `spur` | `Spur.small` | `Bundle.Result` | 4 × 4 | 39 × 39 | 344 | perfect; via Estuary.sharp, Point.no125 |
| `merlin` | `Phase3Small.Merlin.small` | `Duo.Result` | 3 × 3 | 44 × 43 | 310 | perfect; via CruxZephyr.sharp |
| `cygnet` | `Phase3Small.Cygnet.small` | `Duo.Result` | 3 × 3 | 43 × 43 | 335 | perfect; via CruxZephyr.sharp |
| `quayfive` | `QuayFive.small` | `Bundle.Result` | 5 × 5 | 31 × 31 | 345 | perfect; via Estuary.sharp, Point.no125 |
| `quaysix` | `QuaySix.small` | `Bundle.Result` | 6 × 6 | 28 × 28 | 346 | perfect; via Estuary.sharp, Point.no125 |
| `quayseven` | `QuaySeven.small` | `Bundle.Result` | 7 × 7 | 25 × 25 | 346 | perfect; via Estuary.sharp, Point.no125 |
| `quayeight` | `QuayEight.small` | `Bundle.Result` | 8 × 8 | 23 × 23 | 346 | perfect; via Estuary.sharp, Point.no125 |
| `quaynine` | `QuayNine.small` | `Bundle.Result` | 9 × 9 | 22 × 22 | 347 | perfect; via Estuary.sharp, Point.no125 |
| `dockeleven` | `DockEleven.small` | `Bundle.Result` | 11 × 11 | 14 × 14 | 329 | perfect; via Estuary.sharp, Point.no125 |
| `docktwelve` | `DockTwelve.small` | `Bundle.Result` | 12 × 12 | 13 × 13 | 330 | perfect; via Estuary.sharp, Point.no125 |
| `dockfourteen` | `DockFourteen.small` | `Bundle.Result` | 14 × 14 | 12 × 12 | 330 | perfect; via Estuary.sharp, Point.no125 |
| `docksixteen` | `DockSixteen.small` | `Bundle.Result` | 16 × 16 | 11 × 11 | 330 | perfect; via Estuary.sharp, Point.no125 |
| `dockeighteen` | `DockEighteen.small` | `Bundle.Result` | 18 × 18 | 10 × 10 | 331 | perfect; via Estuary.sharp, Point.no125 |
| `docktwentyfour` | `DockTwentyFour.small` | `Bundle.Result` | 24 × 24 | 9 × 9 | 332 | perfect; via Estuary.sharp, Point.no125 |
| `dockthirtytwo` | `DockThirtyTwo.small` | `Bundle.Result` | 32 × 32 | 8 × 8 | 332 | perfect; via Estuary.sharp, Point.no125 |
| `twine` | `Twine.Short.game` | `Phase3Wing.Lace.Result` | 99 × 61 | 3 × 2 | 339 | perfect, 266 unit weights, 965 wins; via Point.no125 |
| `taper` | `Taper.Line.game` | `Phase3Wing.Lace.Result` | 98 × 61 | 3 × 2 | 342 | perfect, 263 unit weights, 954 wins; via Point.no125 |
| `harp` | `Phase3Wing.Harp.game` | `Phase3Wing.Harp.Result` | 98 × 60 | 3 × 2 | 342 | perfect, 262 unit weights, 950 wins; via Point.no125 |
| `binaryBalanced` | `Phase3Wing.Loom.balanced` | `Binary.Result` | 110 × 110 | 2 × 2 | 349 | NOT perfect: coValue 3097/3262, qValue ≤ coValue − 2^−b; via Point.no125 |
| `binaryNarrow` | `Phase3Wing.Loom.thin` | `Binary.Result` | 61 × 159 | 2 × 2 | 349 | NOT perfect: coValue 3097/3262, qValue ≤ coValue − 2^−b; via Point.no125 |
| `skiff` | `Phase3Small.Skiff.small` | `Duo.Result` | 3 × 3 | 42 × 43 | 423 | perfect; via CruxZephyr.sharp |
| `sloop` | `Phase3Small.Sloop.small` | `Duo.Result` | 3 × 3 | 42 × 43 | 339 | perfect; via CruxZephyr.sharp |
| `plum` | `Phase3Wing.Plum.smaller` | `Phase3Wing.Plum.Result` | 49 × 60 | 4 × 2 | 342 | perfect, 183 unit weights, 942 wins; via Point.no125 |
| `plumGrid` | `Phase3Wing.PlumGrid.game` | `Phase3Wing.PlumGrid.Result` | 4 × 4 | 54 × 31 | 370 | perfect; via Point.no125 |
| `irisRoute` | `Phase3Wing.IrisRoute.game` | `SingleRect.Result` | 13 × 15 | 16 × 8 | 355 | perfect; via Point.no125 |
| `iris` | `Phase3Wing.Iris.smaller` | `Phase3Wing.Iris.Result` | 49 × 60 | 4 × 2 | 342 | perfect, 184 unit weights, 948 wins; via Point.no125 |
| `nacre` | `Phase3Wing.Nacre.game` | `Phase3Wing.Harp.Result` | 97 × 60 | 3 × 2 | 342 | perfect, 260 unit weights, 943 wins; via Point.no125 |
| `silicaBalanced` | `Phase3Wing.Silica.balanced` | `FlintBinary.Result` | 108 × 109 | 2 × 2 | 349 | NOT perfect: coValue 3059/3222, qValue ≤ coValue − 2^−b; via Point.no125 |
| `silicaNarrow` | `Phase3Wing.Silica.thin` | `FlintBinary.Result` | 60 × 157 | 2 × 2 | 349 | NOT perfect: coValue 3059/3222, qValue ≤ coValue − 2^−b; via Point.no125 |
| `hex` | `Hex.small` | `Bundle.Result` | 6 × 6 | 31 × 31 | 331 | perfect; via Estuary.sharp, Point.no125 |
| `sept` | `Sept.small` | `Bundle.Result` | 7 × 7 | 28 × 28 | 332 | perfect; via Estuary.sharp, Point.no125 |
| `oct` | `Oct.small` | `Bundle.Result` | 8 × 8 | 25 × 25 | 332 | perfect; via Estuary.sharp, Point.no125 |
| `braidfive` | `BraidFive.small` | `Bundle.Result` | 5 × 5 | 40 × 40 | 308 | perfect; via CruxZephyr.sharp |
| `braidsix` | `BraidSix.small` | `Bundle.Result` | 6 × 6 | 31 × 31 | 309 | perfect; via CruxZephyr.sharp |
| `braidseven` | `BraidSeven.small` | `Bundle.Result` | 7 × 7 | 28 × 28 | 309 | perfect; via CruxZephyr.sharp |
| `braidnine` | `BraidNine.small` | `Bundle.Result` | 9 × 9 | 25 × 25 | 310 | perfect; via CruxZephyr.sharp |
| `pine` | `Pine.small` | `Bundle.Result` | 14 × 14 | 13 × 13 | 295 | perfect; via CruxZephyr.sharp |
| `elm` | `Elm.small` | `Bundle.Result` | 20 × 20 | 10 × 10 | 319 | perfect; via Estuary.sharp, Point.no125 |
| `oak` | `Oak.small` | `Bundle.Result` | 40 × 40 | 7 × 7 | 321 | perfect; via Estuary.sharp, Point.no125 |
| `aspen` | `Aspen.small` | `Bundle.Result` | 22 × 22 | 10 × 10 | 296 | perfect; via CruxZephyr.sharp |
| `ash` | `Ash.small` | `Bundle.Result` | 42 × 41 | 7 × 7 | 298 | perfect; via CruxZephyr.sharp |
| `maple` | `Maple.small` | `Bundle.Result` | 23 × 16 | 13 × 13 | 291 | perfect; via FastFold.fixed |
| `cedar` | `Cedar.small` | `Bundle.Result` | 34 × 23 | 10 × 10 | 292 | perfect; via FastFold.fixed |
| `fir` | `Fir.small` | `Bundle.Result` | 67 × 45 | 7 × 7 | 294 | perfect; via FastFold.fixed |
| `spruce` | `Spruce.small` | `Bundle.Result` | 18 × 11 | 13 × 13 | 295 | perfect; via CruxZephyr.sharp |
| `plainFold` | `Fold65.table.game` | `Phase3Weft.Result` | 65 × 45 | 4 × 4 | 272 | perfect, 238 unit weights; via FastFold.fixed |
| `plainBraid` | `Braid.Frame.table.game` | `Phase3Weft.Result` | 51 × 31 | 4 × 4 | 276 | perfect, 165 unit weights; via CruxZephyr.sharp |
| `plainSaber` | `Saber.table.game` | `Phase3Weft.Result` | 50 × 29 | 4 × 4 | 299 | perfect, 158 unit weights; via Estuary.sharp, Point.no125 |
| `plainEqual` | `Weft.Equal.board.game` | `Phase3Weft.Result` | 41 × 41 | 4 × 4 | 278 | perfect, 164 unit weights; via CruxZephyr.sharp |
| `plainLeft` | `Saber39x40.board.game` | `Phase3Weft.Result` | 39 × 40 | 4 × 4 | 301 | perfect, 157 unit weights; via Estuary.sharp, Point.no125 |
| `plainRight` | `Saber.Balance.board.game` | `Phase3Weft.Result` | 40 × 39 | 4 × 4 | 301 | perfect, 157 unit weights; via Estuary.sharp, Point.no125 |

Companion statements in Deprecated/CheckFrontierAll.lean: `Phase3Small.<Bird>.uniform` (every question pair of that 3 × 3 game has weight 1; for Half, Foil, Knot, Bend, Cord, Reed, Flint, Pearl, Star, Lark, Quill, Gull, Wren, Finch, Tern, Kite, Plover, Murre, Auk, Falcon, Heron, Pipit, Rook, Kestrel, Merlin, Cygnet, Skiff, Sloop) and `Phase3Gap.<Name>.unit_weights` / `Phase3Wing.{Nest,PlumGrid}.unit_weights` (unit weights for the Bundle and grid games).

### 1d. Game-name glossary (one line each)

| Name | Description |
|---|---|
| Gull, Wren, Finch, Tern, Lark, Quill | 3 × 3-question games, answers 50 × 49 … 50 × 50 (see Fjord rows), b = 303; Phase3Small |
| Kite, Plover, Murre, Auk | 3 × 3 games with answers 49×49, 49×48, 50×45, 48×48; b = 305 |
| Falcon, Heron, Pipit, Rook | 3 × 3 games with answers 47×46, 46×45, 45×45, 45×44; b = 308/309 |
| Kestrel, Merlin | 3 × 3 games, answers 44 × 44 and 44 × 43, b = 310 |
| Cygnet | 3 × 3 game, answers 43 × 43, b = 335 (Sail route) |
| Skiff, Sloop | 3 × 3 games, answers 42 × 43, b = 423 and 339 (Skiff/Dory routes) |
| Half, Foil, Knot, Bend, Cord, Reed, Flint, Pearl, Star | 3 × 3 weighted-route games (answers 50–57 × 52–56), b = 338–347, via `Phase3Obstruction.no125` |
| Shard / `Shard.Borrow.small` | 3 × 3 game, answers 58 × 58 (`Fjord.balanced`, b = 338); Shard* modules at Connes/Shard*.lean |
| SaberCase / `Shard.SaberCase.small` | 3 × 3 game, answers 58 × 55 (`Fjord.saber`, b = 346) |
| Saber (`Saber.table`, `Saber.Balance`, `Saber39x40`) | Saber family of boards: 50 × 29 / 40 × 39 / 39 × 40-question 4 × 4-answer tables (plainSaber/plainRight/plainLeft); Connes/Saber*.lean |
| Four, Five, Woven, Loom, Bay, Jet, Drake, Spur | Small-question Bundle games: 4 × 4 (or 5 × 5 for Five) questions, ~39–46 answers, b = 330–344 |
| Hex, Sept, Oct | 6 × 6, 7 × 7, 8 × 8-question Bundle games, b = 331–332 |
| QuayFive…QuayNine | 5×5 … 9×9-question Bundle games, answers 31 down to 22, b = 345–347 |
| DockEleven…DockThirtyTwo | 11×11 … 32×32-question Bundle games, answers 14 down to 8, b = 329–332 |
| BraidFive/Six/Seven/Nine | 5×5 … 9×9-question Bundle games, b = 308–310 |
| Twill | 10 × 10 questions, 15 × 15 answers, b = 327 (also Phase3Wing.Twill proofs for rectangle/nest) |
| Pine, Elm, Oak, Aspen, Ash, Maple, Cedar, Fir, Spruce | Tree-named Bundle games, 14×14 … 67×45 questions, 7–13 answers, b = 291–321 |
| Ten/Eleven/Thirteen/Fourteen/Seventeen/Wing (Fjord) | Re-proofs of the Appendix B Single* / SingleWing tables at b = 317, 294, 317, 294, 290, 355 |
| Paper / Trade (Fjord) | Re-proofs of game D (b = 302) and Shard55 (b = 346) |
| BlockWing.Span (`.smaller`) | 49 × 61-question, 4 × 2-answer rectangle game (`Fjord.rectangle`, b = 342) |
| Nest | 4 × 4-question, 55 × 32-answer nested game (b = 370) |
| Plum / PlumGrid | 49 × 60 (4 × 2 answers, b = 342) and 4 × 4 (54 × 31 answers, b = 370) games |
| Iris / IrisRoute | 49 × 60 (4 × 2, b = 342) and 13 × 15 (16 × 8, b = 355) games |
| Twine (`Twine.Short`), Taper (`Taper.Line`) | Lace games: 99 × 61 and 98 × 61 questions, 3 × 2 answers, b = 339 / 342 |
| Harp, Nacre | 98 × 60 and 97 × 60-question, 3 × 2-answer games, b = 342 |
| Loom (`Phase3Wing.Loom.balanced/thin`) | Binary 2 × 2-answer games 110 × 110 / 61 × 159, not perfect (coValue 3097/3262), b = 349 |
| Silica (`.balanced/.thin`) | Binary games 108 × 109 / 60 × 157, not perfect (coValue 3059/3222), b = 349 |
| Fold65 (`Fold65.table`) | 65 × 45-question, 4 × 4-answer, 238-pair table (plainFold, b = 272) |
| Braid (`Braid.Frame.table`) | 51 × 31-question 4 × 4 table (plainBraid, b = 276); Braid folder = its construction |
| Weft.Equal (`board`) | 41 × 41-question 4 × 4 board (plainEqual, b = 278); Weft folder = 4-answer board framework |
| Osprey (`Phase3Gap/OspreyGame.lean` etc.) | unknown (imported by Fjord; no Fjord theorem is named after it) |
| Cove57 | Graph/scheme underlying companion game C (Connes/Cove57*.lean) |

## 2. Proof techniques and obstructions

| Name | File | Description |
|---|---|---|
| `Crown.Witness θ` | Connes/CrownWitness.lean | Approximate finite-dim. representation (27 unitaries, 41 relator words) of the group, tolerance θ |
| `Hinge.Flux.no` | Connes/HingeFlux.lean | No Crown witness at tolerance 2^−206; gives game D's b = 590 |
| `Hinge.Flux.denial`, Hinge | Connes/HingeFlux.lean, HingeGames.lean | Heat-denial step (`Heat.Denial 115`) feeding Hinge.Flux.no; "HINGE" paper section |
| `Skew.no` (SkewSwing) | Connes/SkewSwing.lean | No Crown witness at tolerance 2^−196; used by Appendix B (`Tradeoff.*.closed`) |
| `Carry.no` | Deprecated/Connes/CarryGames.lean | Superseded obstruction at 2^−192 for the Carry bounds |
| `Binary.necessary` | Connes/Binary/Main.lean | Any perfect separation needs ≥ 3 questions per side and ≥ 3 answers on some side |
| `Point.Witness` / `Phase3Gap.Point.no125` | Connes/Phase3Gap/Point.lean, PointFlint.lean | Self-adjoint unit-HS-norm matrix obstruction excluded at 2^−125 |
| `Phase3Obstruction.no125` | Connes/Phase3Obstruction/FlintResult.lean | Weighted rectangular obstruction at 2^−125, kernel-checked integer schedule |
| `CruxZephyr.sharp` | Connes/Phase3Gap/CruxZephyr.lean | Reading estimate on Braid.Frame: constant 315·η ≤ 2^−125 forces contradiction |
| `Estuary.sharp` | Connes/Phase3Gap/EstuaryReader.lean (Estuary*.lean) | Reading estimate on Saber.table with constant 834098 |
| `FastFold.fixed` | Connes/Phase3Gap/FastFold.lean | Reprices the Fold65 axes with individual costs (constant 66) |
| Corn | Connes/Phase3Gap/Corn.lean | Per-test costs on the 65 × 45 board |
| Silk (SilkFlat/SilkSlim/SilkBundle) | Connes/Phase3Gap/Silk*.lean | Transfer of a reading estimate to Single*/tree Bundle games ("full products and partial alphabets") |
| Heddle | Connes/Phase3Wing/Heddle*.lean | Routing proofs for SingleWing (`Heddle.routed_of`) and bundle fees |
| Weighted (Phase3Small) | Connes/Phase3Small/Weighted*.lean | Weighted-route bounds for Half/Foil/Knot/... (`*_of` lemmas) |
| Ray, Sail, Dory | Connes/Phase3Wing/Ray*, Phase3Small/Sail*, Dory* | Point-at-radius routes for the bird games |
| SpokePrice | Deprecated/Connes/Phase3Gap/SpokePrice.lean | Row payloads (`braidRows`, `saberRows`) feeding the weighted bounds |
| Lace | Connes/Phase3Wing/Lace*.lean | Converts tested-pair counts into rectangular amplitude bound (Twine/Taper) |
| Clip | Connes/Clip*.lean | Ternary-scheme games (`Clip.game s`) and `Clip.bits` exponent arithmetic |
| Crown | Connes/Crown*.lean | Core matrix-group analysis: witness, `tiny`, energy/heat/polar estimates |
| Crest | Connes/Crest*.lean | Solution of the group relations used by Clip57.commuting |
| Duo | Connes/Duo*.lean | Completeness: grid → valid explicit 3 × 3 game (DUO §7) |
| Amplify | Connes/Amplify/ | Table/label encoding used by Duo; Power/Lower moved to Deprecated |
| Dinur | Connes/Dinur/ | Gap-amplification (Dinur-style) machinery for GapFormal; `Dinur.Ticket` gap 2^−276 |
| AltPort / MatrixKit / GaoYuZhi | third_party/gao-yu-zhi/ | Ported Gao–Yu–Zhi analysis (namespace AltPort), MatrixKit modules, `GaoYuZhi.Interface` |
| Support | Support/ | 15 elementary matrix/combinatorics modules importing only Mathlib |

## 3. GapFormal and LowerBd names

| Name | File | Description |
|---|---|---|
| `GapFormal.questions31` | Connes/GapFormal/Questions.lean | Game with 2^31 × 2^31 uniform questions, coValue 1, qValue ≤ 0.495 (witness `questions31Game`) |
| `GapFormal.questions31Game`, `questions31_answers`, `questions31AnswerBits_range` | Connes/GapFormal/NamedQuestions.lean | The named 31-bit game; its answers have L bits with 2^10392 < L < 2^10393 |
| `GapFormal.scalePriceGame` | Connes/GapFormal/NamedScalePrice.lean | The named 832 kB game (witness of `scale_price_bytes`) |
| `GapFormal.scale_price(_bytes/_trials/_flagged)` | Connes/GapFormal/ScalePrice.lean | Game with qValue < 0.499978, ≤ 6,657,612 message bits / 832,202 bytes (4,048 trials) |
| `GapFormal.HalfGap.half_gap_bytes` | Connes/HalfGap/Main.lean | Existence of a game with qValue < 0.499999, ≤ 4,531,056 message bits / 566,382 bytes (2,843 trials) |
| `Dim17` (namespace) | Connes/HalfGap/Decoder/ | The decoder of the 566 kB game: the ScalePrice decoder restated for dimension 17 and degree 13 where these matter; `Names.lean` re-exports the rest |
| `GapFormal.correlated_power` / `correlated_product` | Connes/GapFormal/Correlated*.lean | Conditional repetition for comparison games with correlation ρ < 1 |
| `messageBits` / `messageBytes` (MessageBits) | Connes/GapFormal/MessageBits.lean | Σ ⌈log₂ n⌉ over four alphabets / per-message byte rounding |
| `Comparison`, `Correlation`, `avg` | Connes/GapFormal/Games.lean | Label-equality games; correlation bound on question pairs |
| Headlines | Connes/GapFormal/Headlines.lean | Checks the advertised GapFormal signatures in one environment |
| Ticket (`ticket_product_start`, `product_code(_sharp)`) | Connes/GapFormal/Ticket*.lean | Ticket premise and free comparison power (paper thm:rate) |
| Rim* (RimPlane, RimAdapt, RimFrequency, RimNumber, RimVectors) | Connes/GapFormal/Rim*.lean, Connes/Rim/ | Packed-cost binomial tail / one-word balance (costpacked.tex) |
| `LowerBd.*` (three_needs_four, binary_needs_six, three_two_six, small_answers_questions, total_size, total_bits, fixed_bits, support_size, support_bits) | Connes/LowerBd/Bits.lean, Connes/LowerBd/Support.lean (the last two) | Lower bounds on sizes of any perfect separation (see CheckLowerBd.lean) |

## 4. Folder families

| Folder | Description |
|---|---|
| Connes/Phase3Gap | Fjord theorems, Bundle games (`*Game.lean`), Point/Estuary/CruxZephyr estimates |
| Connes/Phase3Small | 3 × 3 bird-named games and their weighted/ray bounds |
| Connes/Phase3Wing | Rectangular and few-question games (Nest, Plum, Iris, Harp, Lace, Loom, Silica, Heddle, Twill) |
| Connes/Phase3Weft | 4 × 4-answer board results (`Phase3Weft.Result`, plain* theorems) |
| Connes/Phase3Obstruction | Integer-certificate matrix obstructions (`no125`) |
| Connes/Tradeoff | Appendix B games and result types |
| Connes/I3322 | The maximal quantum value of the Bell inequality I₃₃₂₂ is attained only in infinite dimension |
| Connes/Attain | Commuting-operator strategies with winning probability exactly 1 for the headline games |
| Connes/HalfGap | The 566 kB theorem: `Lemmas` (shared estimates), `Decoder` (dimension 17), `Game` (construction and cost), `Main` |
| Connes/GapFormal, Connes/LowerBd | Amplification/communication theorems and lower bounds |
| Deprecated/ | Modules no advertised theorem uses (Carry chain, etc.) |
| ATCut*, Pin*, Short*, Six*, Root*, etc. | Many other Connes subfolders: search intermediates; individual meaning not determined (unknown) |

## 5. Names only in the development tree (not in this repo)

None of these is proved here. Their status is recorded in [UNPORTED.md](UNPORTED.md).

| Name | Description (from README) |
|---|---|
| `Phase3Gap.July` (July) | ~100 game bounds from one development lane; e.g. `July.paper` b = 294, `July.plainBraid` b = 270 — not in this repo |
| `AgyGap.Wave1` (Wave1) | ~100 bounds from another development lane, e.g. `Wave1.tern` b = 290, `dockthirtytwo` b = 316 — not in this repo |
| `AgyGap.AgyDouble` | Game D at b = 288 — not in this repo (AgyGap folder absent) |
| AgyGap (folder) | Mentioned in Deprecated/README and GOLF.md, but `Connes/AgyGap` does not exist here |
| `AgyGap.CarinaMeridian` | Dev-tree only; content unknown |
| `Wave1.spinelBalanced` / `spinelThin` (Spinel) | Non-perfect binary games 92 × 92 / 126 × 60 at b = 330 — dev tree only |
| `Jasper.jasper` | 97 × 59-question, 3 × 2-answer game, b = 370 — dev tree only |
| Laurel (`Laurel/PRICE.md`) | Development-tree note on the construction behind the ~3.03 Mbit communication claim; not in this repo |
| `Dinur/TOTAL.md` | Development-tree note on total communication; not in this repo (the Lean folder Connes/Dinur does exist here) |
| `three_two_five_six`, `binary_opposite_four`, `binary_volume`, `half_large`, `half_seven_grid`, `half_seventeen`, `half_3888`, `half_thirteen_bits` | Development-tree lower bounds, not ported; statements in [UNPORTED.md](UNPORTED.md) |
| Linden | Not found anywhere in this repo — unknown |

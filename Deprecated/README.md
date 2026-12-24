# Deprecated

Lean files that the default build no longer needs. Nothing here is imported by the `Connes`
library, and `lake build` does not build it. To build everything in this folder:

```sh
lake build Deprecated
```

The module `Connes.X` that moved here is now `Deprecated.Connes.X`. Lean namespaces and
theorem names are unchanged.

## What decides that a file or declaration is here

A declaration stays in `Connes/` if one of the following uses it, directly or through other
declarations, in its statement or proof, or names it in source:

* a theorem or definition printed by a `Check*.lean` file, stated in `docs/PORT.md` or checked in
  `Connes/GapFormal/Headlines.lean`;
* a name cited in `README.md`, `paper/PAPER.md`, `notes/REVIEW.md` or the notes on the tools;
* any declaration in `Connes/GapFormal` or `Connes/LowerBd` (and, when the split was made, in
  those folders as they then were, and in `Connes/AgyGap`).

Everything else in the other `Connes` files that do not use Lean's `module` keyword is here.
The files that use the `module` keyword (117, mostly the reduced companion-game chain), `LeanMipstar`,
`Support` and `third_party` were left as they were.

## Contents

| Group | Files | What it is | Superseded by |
|---|---:|---|---|
| `Connes/CarryGames.lean`, `Connes/CarryTrade.lean` and the seven modules only they use (`CarryCut`, `CarryCharge`, `CarryShear`, `CarryWalk`, `ATCutMassFit/*`) | 9 | `Carry.no` (tolerance 2⁻¹⁹²) and the bounds `Carry.paper` (b = 562), `Carry.other` (612), `Carry.ten` (583), `Carry.eleven` (533), `Carry.thirteen` (571), `Carry.fourteen` (521), `Carry.seventeen` (484), `Carry.singleWing` (788). [CheckCarry.lean](CheckCarry.lean) prints them. | `Phase3Gap.Fjord.paper` (302), `trade` (346), `ten` (317), `eleven` (294), `thirteen` (317), `fourteen` (294), `seventeen` (290), `wing` (355): the same eight game tables and result types, smaller exponents. Checked by `CheckFrontier.lean`. |
| Other whole modules, moved unchanged apart from their import lines | 412 | Modules in which no declaration is used as described above. By folder: `Phase3Obstruction` 210, `Phase3Small` 44, `Phase3Gap` 39, `Phase3Wing` 30, top level 28, `Weighted` 12, `PinScore` 8, `Accel` 8, `RootSOS` 6, `Lines` 5, others 22. Most are alternative tolerances, schedules and tables from the search for the obstruction and the game bounds. | The obstruction and game statements that `Phase3Gap.Fjord` and the `GapFormal` theorems use, which stay in `Connes/`. No single theorem is claimed to imply each of them. |
| Modules that nothing imports since `Connes/GapFormal` was reduced | 94 | `Amplify.Power` and `Amplify.Lower` (product-correlation identities and a lower bound that used attainment of the commuting value), the signal ticket chain (`AgyGap.AgyTicket`, `Dinur.SignalTicket`), 12 further `Dinur` modules and 78 `Phase3Obstruction` modules (`Arc*`, `Lumen*`, `Meridian*`, `Solar*`, `Sundial*`). Moved unchanged apart from their import lines. Twelve of them already had a remainder file of the same path here, so the moved module has the suffix `Base` (for example `Deprecated.Connes.Dinur.BeamLimitBase`) and the remainder file imports it. `LeanMipstar.ParRep.Anchor` stays where it is but is imported only from here; the six `LeanMipstar.NPA` modules were too, until `Connes/Attain` used them again. | The `GapFormal` proofs take a maximum over the closure of the finite probability tables and use the original `Dinur.Ticket` bound, so they no longer need these. |
| Remainders of modules that stay | 650 | `Deprecated/Connes/X.lean` holds the declarations cut from `Connes/X.lean` (2,132 in all), with the same namespaces, variables and local notation. It imports `Connes.X`. (Counts are from the original split; moving `nacre` and `silicaBalanced` back added three more such files: `Phase3Wing/LaceBound`, `Phase3Wing/Silica` and `PinSide/Final`.) | Not used by any theorem that stays. |

Outside `Connes/GapFormal`, `Connes/AgyGap` and `Connes/LowerBd` nothing was deleted: a
declaration of the earlier tree is either still in `Connes/` or in the file of the same path
here (or its `Base` companion). Those three folders were rewritten in place instead, and
helper lemmas that their shorter proofs no longer need were removed. [docs/GOLF.md](../docs/GOLF.md)
lists what.

## Frontier games moved from `Phase3Gap.Fjord`

The default build keeps the ten `Phase3Gap.Fjord` theorems on game tables the paper or README cite (`paper`, `trade`, `ten`, `eleven`, `thirteen`, `fourteen`, `seventeen`, `wing`, `nacre`, `silicaBalanced`) and the modules they, `GapFormal` and `LowerBd` need. The other 85 theorems are in `Deprecated/Connes/Phase3Gap/Fjord.lean`, which imports `Connes.Phase3Gap.Fjord`; `Deprecated/CheckFrontierAll.lean` prints them and compares their tables. At the original move, 87 theorems and the 503 modules that only they used came here with `git mv` (143 with the `Base` suffix); `nacre`, `silicaBalanced` and the 105 of those modules that they need have since moved back, except for the declarations of six of them that the two theorems do not use. By folder, at the original move: `Phase3Small` 198, `Phase3Wing` 128, `Phase3Gap` 91, `PinScore` 28, `PinSide` 18, `PinBalance` 12, `top level` 6, `BinaryScore` 5, `SyncScore` 5, `Twine` 3, `EventScore` 2, `Phase3Weft` 2, `Taper` 2, `Braid` 1, `Pack` 1, `ThinRepeat` 1.

Each moved theorem states `coValue = 1` and `qValue ≤ 1 − 2⁻ᵇ`, except the three binary games, which state `qValue ≤ coValue − 2⁻ᵇ` with `coValue < 1` (`Binary.Result`, `FlintBinary.Result`).

| Theorem | Game | Questions | Answers | b |
|---|---|---|---|---:|
| `gull` | `Gull.small` | 3 × 3 | 50 × 49 | 303 |
| `wren` | `Wren.small` | 3 × 3 | 50 × 48 | 303 |
| `finch` | `Finch.small` | 3 × 3 | 50 × 47 | 303 |
| `tern` | `Tern.small` | 3 × 3 | 50 × 46 | 303 |
| `kite` | `Kite.small` | 3 × 3 | 49 × 49 | 305 |
| `plover` | `Plover.small` | 3 × 3 | 49 × 48 | 305 |
| `murre` | `Murre.small` | 3 × 3 | 50 × 45 | 305 |
| `auk` | `Auk.small` | 3 × 3 | 48 × 48 | 305 |
| `falcon` | `Falcon.small` | 3 × 3 | 47 × 46 | 308 |
| `heron` | `Heron.small` | 3 × 3 | 46 × 45 | 309 |
| `pipit` | `Pipit.small` | 3 × 3 | 45 × 45 | 308 |
| `rook` | `Rook.small` | 3 × 3 | 45 × 44 | 308 |
| `balanced` | `Shard.Borrow.small` | 3 × 3 | 58 × 58 | 338 |
| `saber` | `Shard.SaberCase.small` | 3 × 3 | 58 × 55 | 346 |
| `half` | `Half.small` | 3 × 3 | 57 × 55 | 346 |
| `foil` | `Foil.small` | 3 × 3 | 57 × 53 | 347 |
| `knot` | `Knot.small` | 3 × 3 | 56 × 56 | 338 |
| `bend` | `Bend.small` | 3 × 3 | 52 × 55 | 346 |
| `cord` | `Cord.small` | 3 × 3 | 54 × 55 | 339 |
| `reed` | `Reed.small` | 3 × 3 | 54 × 53 | 339 |
| `flint` | `Flint.small` | 3 × 3 | 51 × 53 | 339 |
| `pearl` | `Pearl.small` | 3 × 3 | 50 × 53 | 347 |
| `star` | `Star.small` | 3 × 3 | 52 × 52 | 339 |
| `lark` | `Lark.small` | 3 × 3 | 50 × 51 | 303 |
| `quill` | `Quill.small` | 3 × 3 | 50 × 50 | 303 |
| `rectangle` | `BlockWing.Span.smaller` | 49 × 61 | 4 × 2 | 342 |
| `nest` | `Phase3Wing.Nest.game` | 4 × 4 | 55 × 32 | 370 |
| `five` | `Five.small` | 5 × 5 | 34 × 34 | 339 |
| `four` | `Four.small` | 4 × 4 | 46 × 46 | 330 |
| `woven` | `Woven.small` | 4 × 4 | 43 × 43 | 330 |
| `loom` | `Loom.small` | 4 × 4 | 43 × 41 | 340 |
| `bay` | `Bay.small` | 4 × 4 | 41 × 41 | 342 |
| `twill` | `Twill.small` | 10 × 10 | 15 × 15 | 327 |
| `kestrel` | `Phase3Small.Kestrel.small` | 3 × 3 | 44 × 44 | 310 |
| `jet` | `Jet.small` | 4 × 4 | 40 × 40 | 344 |
| `drake` | `Drake.small` | 4 × 4 | 40 × 39 | 344 |
| `spur` | `Spur.small` | 4 × 4 | 39 × 39 | 344 |
| `merlin` | `Phase3Small.Merlin.small` | 3 × 3 | 44 × 43 | 310 |
| `cygnet` | `Phase3Small.Cygnet.small` | 3 × 3 | 43 × 43 | 335 |
| `quayfive` | `QuayFive.small` | 5 × 5 | 31 × 31 | 345 |
| `quaysix` | `QuaySix.small` | 6 × 6 | 28 × 28 | 346 |
| `quayseven` | `QuaySeven.small` | 7 × 7 | 25 × 25 | 346 |
| `quayeight` | `QuayEight.small` | 8 × 8 | 23 × 23 | 346 |
| `quaynine` | `QuayNine.small` | 9 × 9 | 22 × 22 | 347 |
| `dockeleven` | `DockEleven.small` | 11 × 11 | 14 × 14 | 329 |
| `docktwelve` | `DockTwelve.small` | 12 × 12 | 13 × 13 | 330 |
| `dockfourteen` | `DockFourteen.small` | 14 × 14 | 12 × 12 | 330 |
| `docksixteen` | `DockSixteen.small` | 16 × 16 | 11 × 11 | 330 |
| `dockeighteen` | `DockEighteen.small` | 18 × 18 | 10 × 10 | 331 |
| `docktwentyfour` | `DockTwentyFour.small` | 24 × 24 | 9 × 9 | 332 |
| `dockthirtytwo` | `DockThirtyTwo.small` | 32 × 32 | 8 × 8 | 332 |
| `twine` | `Twine.Short.game` | 99 × 61 | 3 × 2 | 339 |
| `taper` | `Taper.Line.game` | 98 × 61 | 3 × 2 | 342 |
| `harp` | `Phase3Wing.Harp.game` | 98 × 60 | 3 × 2 | 342 |
| `binaryBalanced` | `Phase3Wing.Loom.balanced` | 110 × 110 | 2 × 2 | 349 |
| `binaryNarrow` | `Phase3Wing.Loom.thin` | 61 × 159 | 2 × 2 | 349 |
| `skiff` | `Phase3Small.Skiff.small` | 3 × 3 | 42 × 43 | 423 |
| `sloop` | `Phase3Small.Sloop.small` | 3 × 3 | 42 × 43 | 339 |
| `plum` | `Phase3Wing.Plum.smaller` | 49 × 60 | 4 × 2 | 342 |
| `plumGrid` | `Phase3Wing.PlumGrid.game` | 4 × 4 | 54 × 31 | 370 |
| `irisRoute` | `Phase3Wing.IrisRoute.game` | 13 × 15 | 16 × 8 | 355 |
| `iris` | `Phase3Wing.Iris.smaller` | 49 × 60 | 4 × 2 | 342 |
| `silicaNarrow` | `Phase3Wing.Silica.thin` | 60 × 157 | 2 × 2 | 349 |
| `hex` | `Hex.small` | 6 × 6 | 31 × 31 | 331 |
| `sept` | `Sept.small` | 7 × 7 | 28 × 28 | 332 |
| `oct` | `Oct.small` | 8 × 8 | 25 × 25 | 332 |
| `braidfive` | `BraidFive.small` | 5 × 5 | 40 × 40 | 308 |
| `braidsix` | `BraidSix.small` | 6 × 6 | 31 × 31 | 309 |
| `braidseven` | `BraidSeven.small` | 7 × 7 | 28 × 28 | 309 |
| `braidnine` | `BraidNine.small` | 9 × 9 | 25 × 25 | 310 |
| `pine` | `Pine.small` | 14 × 14 | 13 × 13 | 295 |
| `elm` | `Elm.small` | 20 × 20 | 10 × 10 | 319 |
| `oak` | `Oak.small` | 40 × 40 | 7 × 7 | 321 |
| `aspen` | `Aspen.small` | 22 × 22 | 10 × 10 | 296 |
| `ash` | `Ash.small` | 42 × 41 | 7 × 7 | 298 |
| `maple` | `Maple.small` | 23 × 16 | 13 × 13 | 291 |
| `cedar` | `Cedar.small` | 34 × 23 | 10 × 10 | 292 |
| `fir` | `Fir.small` | 67 × 45 | 7 × 7 | 294 |
| `spruce` | `Spruce.small` | 18 × 11 | 13 × 13 | 295 |
| `plainFold` | `Fold65.table.game` | 65 × 45 | 4 × 4 | 272 |
| `plainBraid` | `Braid.Frame.table.game` | 51 × 31 | 4 × 4 | 276 |
| `plainSaber` | `Saber.table.game` | 50 × 29 | 4 × 4 | 299 |
| `plainEqual` | `Weft.Equal.board.game` | 41 × 41 | 4 × 4 | 278 |
| `plainLeft` | `Saber39x40.board.game` | 39 × 40 | 4 × 4 | 301 |
| `plainRight` | `Saber.Balance.board.game` | 40 × 39 | 4 × 4 | 301 |

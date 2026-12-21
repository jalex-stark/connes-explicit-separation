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
* a name cited in `README.md`, `paper/PAPER.md`, `docs/REVIEW.md` or the notes on the tools;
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
| Modules that nothing imports since `Connes/GapFormal` was reduced | 94 | `Amplify.Power` and `Amplify.Lower` (product-correlation identities and a lower bound that used attainment of the commuting value), the signal ticket chain (`AgyGap.AgyTicket`, `Dinur.SignalTicket`), 12 further `Dinur` modules and 78 `Phase3Obstruction` modules (`Arc*`, `Lumen*`, `Meridian*`, `Solar*`, `Sundial*`). Moved unchanged apart from their import lines. Twelve of them already had a remainder file of the same path here, so the moved module has the suffix `Base` (for example `Deprecated.Connes.Dinur.BeamLimitBase`) and the remainder file imports it. Seven `LeanMipstar` modules (`NPA.*`, `ParRep.Anchor`) stay where they are but are now imported only from here. | The `GapFormal` proofs take a maximum over the closure of the finite probability tables and use the original `Dinur.Ticket` bound, so they no longer need these. |
| Remainders of modules that stay | 650 | `Deprecated/Connes/X.lean` holds the declarations cut from `Connes/X.lean` (2,132 in all), with the same namespaces, variables and local notation. It imports `Connes.X`. | Not used by any theorem that stays. |

Outside `Connes/GapFormal`, `Connes/AgyGap` and `Connes/LowerBd` nothing was deleted: a
declaration of the earlier tree is either still in `Connes/` or in the file of the same path
here (or its `Base` companion). Those three folders were rewritten in place instead, and
helper lemmas that their shorter proofs no longer need were removed. [docs/GOLF.md](../docs/GOLF.md)
lists what.

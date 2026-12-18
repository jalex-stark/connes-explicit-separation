# Withheld: port of Gao–Yu–Zhi's analysis files

The 369 Lean modules that belong in this directory are a Lean 4.28 / Mathlib
v4.28.0 port of files from Gao, Yu and Zhi's public formalization
`explicit-linear-system-game-formalization`, commit
`714041680d5a7125d0f475d63241e433fce65713`. The original work is theirs and
their repository carries no license, so the port is not redistributed here.

`../../../WITHHELD.sha256` lists the withheld files with their checksums; see `../../../WITHHELD.md`.
`../../../../notes/AltPort/README.md` describes the port and its interface.

The audited theorem `MIPStar.Connes.Clip57.separation` imports these modules,
so it cannot be rebuilt from this repository until they are restored.

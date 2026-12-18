# Withheld files

`WITHHELD.sha256` lists 386 Lean modules that belong to the audited closure
and are not distributed in this repository. Paths are relative to this
directory. Each checksum equals the corresponding line of `AUDITED.sha256`.

They are withheld because they are ported or adapted from Gao, Yu and Zhi's
formalization `explicit-linear-system-game-formalization` (commit
`714041680d5a7125d0f475d63241e433fce65713`), which is public but carries no
license.

- 369 modules under `scratch/connes/AltPort/`: a port of their analysis files
  to Lean 4.28 / Mathlib v4.28.0.
- 17 other modules, chosen by two mechanical tests: the file header says it
  adapts their code, or at least three lines of 50 or more characters
  (imports, `open` lines and comments excluded) coincide with lines of their
  files or of the port.

Modules that only cite their results, or share one or two generic lines, are
included. This selection is a precaution taken by an AI reviewer, not a legal
determination.

`rebuild.py` stops with a message while these files are missing.

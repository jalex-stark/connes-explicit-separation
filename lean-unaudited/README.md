# Modules outside the audited closure

Everything in this directory was written and compiled by the authoring agent
only. Nothing here has been independently rebuilt or reviewed.

- `scratch/connes/` holds the modules that the paper's Appendix A cites and
  that are not part of the audited closure in `../lean/`. Most are in the
  closure of the main theorem; a few (`AltInternality`, `Thom/*`,
  `HeatTight`, `RootSOS/Audit`, `Clip57Counts`) belong to side results. They are here so
  that the statements can be read. They do not build on their own.
- `DOUBLE_CLOSURE.sha256` lists the 2,742 `scratch.connes` modules in the
  import closure of `MIPStar.Connes.Double.First.closed` (the paper's main
  theorem) with their checksums at the time of writing. 846 of them are also
  in the audited closure. The closure also imports 876 modules of a separate
  base project, of which only four are in this repository, and withheld files
  (see `../lean/WITHHELD.md`; the manifest names 371 `AltPort` modules, two
  more than the audited closure uses).

Packaging this closure for an outside rebuild, with its imports trimmed, is
the main outstanding task before the main theorem can be called audited.

# Checking source overlap

Run `python3 tools/analysis/overlap.py .lake/packages/thom_game` from the
repository root after fetching dependencies to reproduce the [line
comparison](../../third_party/gao-yu-zhi/OVERLAP.md). The script reads the
pinned upstream Git objects and compares them with the local proof tree.

The remaining notes describe historical Lean 4.28 tooling. The current
branch imports the upstream package directly on Lean 4.35. The archived
scripts and data below apply only to the earlier source layout.

# How the public tree was cut out of the working development

The proofs were developed inside a larger private Lean project, under the
module prefix `scratch.connes.`, on top of that project's own library
(`LeanMipstar`). The public tree is the part that
`MIPStar.Connes.Clip57.separation` needs:

- the 581 modules of prefix `scratch.connes.` in the import closure of
  `scratch.connes.Clip57`, taken from the private branch on which the
  third-party part had been reduced to 89 ported modules (commit `883bb8f`
  there);
- 7 modules of `LeanMipstar`. The working files import far more of that
  library than they use. `Needed.lean.txt` computes the kernel-level dependency
  closure of a theorem (every constant reachable through types and values)
  and lists the modules that contain at least one such constant; for this
  theorem the answer within `LeanMipstar` was these seven modules, and an
  import of any other `LeanMipstar` module is replaced by that module's own
  imports.

`../needed_modules.txt` is the resulting list (588 modules; the generated
interface module makes 589 in the build).
`../restructure.py` copies those modules, renames them
(`scratch.connes.AltPort.X` and `scratch.connes.MatrixKit.X` to `GaoYuZhi.…`
under `third_party/gao-yu-zhi/`, everything else to `Connes.…`), rewrites the
import lines, sends every import of a third-party module from our side to
`GaoYuZhi.Interface`, and writes that interface module. Relative to that private branch, apart from import
lines, comment headers on the MatrixKit files and the hand-written `Connes/GyzInterface.lean` (in `../overrides/`,
which carries no declarations), no source line is changed. The fresh-clone
build recorded in `logs/` is the check that nothing needed was lost.

`Needed.lean.txt` is kept as a record of method. It does not run in this
repository, because it imports the original module names.

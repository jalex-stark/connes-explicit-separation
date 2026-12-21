# How to check the release

[docs/BUILD.md](../../docs/BUILD.md) gives the build and check commands.
The four local libraries are `LeanMipstar`, `Connes`, `GaoYuZhi` and
`Support`. The default Lake target builds the `Connes` library and
the other modules it imports. There are 2,298 modules between them.

For Double, the starting point was the trimmed proof from the earlier
rebuild against the larger port. The game and its auxiliary proofs were
connected to the 89-module port, including new lemmas in
[`Connes/MatrixSupport/`](../../Connes/MatrixSupport) and explicit
Mathlib imports and instance arguments. For the additional games, the
working development's type and proof dependencies were used to retain
the required modules and omit declarations unrelated to the game roots.
[CarryTrade](../../Deprecated/Connes/CarryTrade.lean) imported the seven layouts; it has since
moved to [`Deprecated/`](../../Deprecated/README.md), and the check files import the layouts directly.
Some elementary parts of MatrixKit have since been reproved in
[`Support/`](../../Support/README.md). The release needs no working-tree
files, old extraction scripts or private project cache.

### Checks and limitations

* [check_tree.py](check_tree.py) checks the import graph with a simple
  source scan. It checks that no local library module is absent from
  the union of the three advertised import closures. With `--logs logs`
  it also checks the list of printed theorems, allowed axioms and
  evaluated table dimensions in the release records.
* [Replay.lean](Replay.lean) loads the local object files as data and
  selects the kernel constants used in the types and bodies starting
  from the advertised results, including constructors of inductives
  (15 roots now; the saved log covers 24, the nine `Carry` results having
  since moved to `Deprecated/`).
  It rejects project axioms, unsafe and partial declarations and opaque
  definitions in that closure. Lean's `Environment.replay'` checks the
  selected declarations in a kernel initialized with Mathlib. The tool
  compares types and bodies after replay, checks reachability again and
  reports the union of the axioms. This uses the same installed kernel
  as the build. Mathlib and its transitive dependencies are trusted.
  The [fresh replay](../../logs/phase3-replay.log) selected 16,534
  declarations, including 13,815 theorems. All selected declarations
  were reached after replay and every type and body agreed. The only
  axioms reported were `propext`, `Classical.choice` and `Quot.sound`.
* [compare_matrixkit.py](compare_matrixkit.py) extracts the names of the
  four old modules' public declarations from commit `a25633d` and compares
  their printed types with the recorded SHA-256 digests from before the
  replacement. The probes use `#check @` with explicit parameters,
  universes, full names and proofs. They also compare the source export
  sets. A second built checkout can be checked with `--also PATH`. This
  comparison is against the earlier Lean 4.28 port. Equality of printed
  types says nothing about proof independence or definition bodies.
* [overlap.py](overlap.py) compares the long lines of the local sources
  with the Git objects of the pinned upstream formalization. See the
  [attribution notes](../../third_party/gao-yu-zhi/README.md).

The historical extraction procedure below describes the earlier
companion-only tree. Its file list and override script are retained for
provenance. They cannot regenerate this larger release.

## Historical extraction of the companion-only tree at `a25633d`

The proofs were developed inside a larger private Lean project, under the
module prefix `scratch.connes.`, on top of that project's own library
(`LeanMipstar`). That version of the public tree is the part that
`MIPStar.Connes.Clip57.separation` needs:

- the 581 modules of prefix `scratch.connes.` in the import closure of
  `scratch.connes.Clip57`, taken from the private branch on which the
  third-party part had been reduced to 89 ported modules (commit `883bb8f`
  there);
- 7 modules of `LeanMipstar`. The working files import far more of that
  library than they use. `Needed.lean` computes the kernel-level dependency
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

`Needed.lean` is kept as a record of method. It does not run in this
repository, because it imports the original module names.

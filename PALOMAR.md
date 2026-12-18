# Palomar preparation on Lean 4.35

**Local draft only.** Nothing has been submitted, registered or published
through Palomar. The [licence file](LICENSE) is a placeholder. Two human
names and the licence identifier in [formalization.yaml](formalization.yaml)
remain placeholders. A fresh build, both statement checks, the local
comparator and independent kernel replay passed on macOS. The same
exports passed a second local replay on Linux arm64.

## What the comparator checks

[Challenge.lean](Challenge.lean) imports only Mathlib. It repeats the
definitions used by the proof in [Defs.lean](LeanMipstar/Game/Defs.lean)
and the definition of [validity](LeanMipstar/Game/Valid.lean). Its three
deliberate proof holes mark the
statements for [Solution.lean](Solution.lean). The two modules define the
same names and must be built separately. The [comparator](comparator.json)
permits only `propext`, `Quot.sound` and `Classical.choice`.

All three names have prefix `MIPStar.Connes.`.

| Target | Meaning | Proof |
| --- | --- | --- |
| `three_question_separation` | A valid 3 × 3 game with 61 × 58 answers, nine unit weights, commuting value 1 and finite-dimensional value at most 1 − 2⁻⁵⁹⁰ | [`Double.First.closed` and `uniform`](Connes/DoubleGames.lean) |
| `two_questions_do_not_suffice` | If the commuting value is 1 and the finite-dimensional value is strictly smaller, each player needs at least three questions | [`Binary.necessary`](Connes/Binary/Main.lean) |
| `small_answer_separation` | A valid 150 × 86 game with 3 × 2 answers, commuting value 1 and finite-dimensional value at most 1 − 2⁻¹²³⁵ | [`Clip57.separation` and `sizes`](Connes/Clip57.lean) |

A `CGame` is a pair of finite lists with alphabet sizes. Its question
weights are nonnegative integers. Repeated weights add. The quotient by
total in-range weight is zero at total weight zero. Both examples require
positive weight and nonempty answer sets. The tensor-product value is a
supremum over all finite local dimensions, unit vectors and POVMs. A vector
state suffices because a mixed state can be purified using an extra local
factor. The commuting supremum allows a common Hilbert space in `Type`,
with no dimension bound, a unit vector and commuting measurements.

The existential statements omit the tables. The proofs supply
`Double.First.small` and `Clip57.game` as witnesses. [Check.lean](Check.lean)
compares the former with [data/double_table.txt](data/double_table.txt)
byte for byte when run from the repository root. No proof reads the file.
[CheckTradeoff.lean](CheckTradeoff.lean) inspects seven additional games and
the stronger signed bounds, including `Carry.paper` for the same first game.
Those results lie outside the three comparator targets.

## Local checks

The [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json)
use `leanprover/lean4:v4.35.0-rc3`, matching the pinned Mathlib and
`thom_game` dependencies. [Connes/GyzInterface.lean](Connes/GyzInterface.lean)
imports ten upstream analysis modules. The 4.28 backport and its derived
MatrixKit files have been removed from this branch. See the
[attribution and rights notes](third_party/gao-yu-zhi/README.md).

From a clean checkout with elan and the pinned toolchain available, run

```sh
lake exe cache get
lake build
lake build LeanMipstar
lake env lean --tstack=65536 -j1 Check.lean
lake env lean --tstack=65536 -j1 CheckTradeoff.lean
```

The metadata parser, [v0.4 schema][schema] and comparator parser accept the
file structure. This cannot establish the truth of declarations about people,
provenance, rights or review. All 1,178 Lean sources begin with `module` and
pass the registry's static 10,000-line limit. The Challenge has 189 lines
and 8,080 bytes. The ten package revisions in the manifest are full Git
commit hashes.

For a Linux checkout with a working bubblewrap installation, the normal
statement check is `lake comparator --config comparator.json`. To compile
the Challenge separately and inspect each exported file locally,
[tools/check_exports.py](tools/check_exports.py) takes an unused work
directory and the path of `con-ron` from Lean `v4.37.0-rc2`. It needs
Python 3, this project's toolchain and the existing builds. From a
trusted checkout, run

```sh
python3 tools/check_exports.py ../comparison --con-ron /path/to/con-ron
```

On macOS, the optional `--trusted-local-exports` switch skips bubblewrap
for comparison of the two local exports. The driver builds the statement
under a fresh module name with only Mathlib and its pinned dependencies on
the search path. It compares the two exports with the pinned Lean version
and passes the same solution export to `con-ron --jobs=2 --verified`.
Use this local procedure only on trusted inputs. It lacks the registry's
isolation and protection of build outputs.

## Local evidence

The [rebuild record](logs/palomar/rebuild.log) and
[full build log](logs/palomar/build.log) refer to source commit
`b8da1da4f341d4f5ca46bceae76c727e6b6556ef`. A clean clone on arm64 macOS
started with no `.lake`, fetched the ten pinned packages and restored
8,959 Mathlib cache files. It compiled 358 upstream analysis modules,
1,163 local `Connes` modules, 11 local `LeanMipstar` modules and the
Challenge and Solution. The build and both standalone checks took 33
minutes 37 seconds together on a five-core allocation. The scheduler
reported a peak of 5.4 GB. The logs include linter warnings. All three
proof-hole warnings come from the statements in Challenge.

All 1,116 axiom reports printed during the build use only the permitted
axioms. The [two-game check](logs/palomar/check.log) and
[tradeoff check](logs/palomar/tradeoff.log) contain 27 more such reports.
Both outputs matched the initial development run byte for byte. The
earlier [companion](logs/fresh-clone-check.log) and
[Double](logs/double-rebuild-check.log) printouts of statements,
definitions and axioms also occur in the first of these outputs, in the
same order, up to the new `@[expose]` markers.

The pinned verifier's package checks confirmed the Mathlib commit's
official ancestry and the nine-package closure of its manifest. The
other dependency, `thom_game`, is outside that trusted closure. The
project and that package passed the verifier's test for committed build
artifacts. No dependency shadows the two comparator modules.

The [macOS comparison log](logs/palomar/exports.log) records the 36 export
targets, file sizes, SHA-256 digests and verdicts. Lean's comparator
matched the three statements to the isolated Challenge, then its default
kernel accepted the solution. The independent `con-ron` checker from
[Lean v4.37.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc2)
accepted 81,540 declarations in verified mode on the identical solution
export. The comparison took 452.6 seconds and the independent replay
77.5 seconds. This was a local run on trusted inputs with
`--trusted-local-exports`. The recorded sandbox warning matters. Neither
this result nor the metadata checks constitute a registry preflight.

## Replay of the same exports on Linux

The [Linux log](logs/palomar/linux.log) includes the container settings
and tool hashes. A separate Linux arm64 run matched the two export
digests and `comparator.json` to the macOS run. The default Lean kernel
accepted the solution and `con-ron --verified` accepted the same 81,540
declarations. The container had no network, ran as an unprivileged user
with all capabilities dropped and had read-only inputs. Its writable
scratch space was temporary. The comparator took 403 seconds and the
independent replay took 76 seconds. Peak memory in the container was
3.28 GiB, with a limit of 6 GiB.

This test reused the macOS exports. A Linux build from source, the
verifier's nested bubblewrap environment and its pinned x86-64 binary
remain untested here. The arm64 Linux checker used here came from the same
official release as the x86-64 binary. The container isolated the local run, while Lake's own sandbox
was disabled, as the log records.

To repeat on Linux arm64 or a local arm64 Docker VM, use the exports
created above. Download and extract the
[Linux arm64 Lean 4.35 archive](https://github.com/leanprover/lean4/releases/download/v4.35.0-rc3/lean-4.35.0-rc3-linux_aarch64.tar.zst)
and `bin/con-ron` from the
[Linux arm64 Lean 4.37 archive](https://github.com/leanprover/lean4/releases/download/v4.37.0-rc2/lean-4.37.0-rc2-linux_aarch64.tar.zst).
Check both archive digests against the log before using the binaries.
With the extracted directories next to the repository, run from its root

```sh
docker pull --platform linux/arm64 buildpack-deps@sha256:d9fa089b548818a571c07903daffdda163d38b0c835915967a381285b9a993cb
bash tools/check_linux_exports.sh --trusted-local-exports ../comparison \
  ../lean-4.35.0-rc3-linux_aarch64 ../lean-4.37.0-rc2-linux_aarch64/bin/con-ron
```

## Before any public action

1. Review the statements, game model, attribution, AI-use account and
   [prior review](REVIEW.md). The audit of an earlier version does not
   establish correctness of this port or of the exposition.
2. Resolve redistribution rights, including adapted proofs. The upstream
   commit has no licence file. A separate dependency still matters when a
   verification service archives dependencies. No permission is assumed.
   The human author must choose a licence, supply its full text at the
   root and replace `LICENSE_SPDX_ID` with the matching identifier.
3. Supply accurate human authors and responsible maintainers, replacing
   `AUTHOR_NAME` and `RESPONSIBLE_MAINTAINER_NAME`. Recheck the metadata
   against the [submission standard][policy] and [template][template].
4. A human must decide whether to publish the exact commit and proceed
   with a public preflight or submission. The [workflow][workflow] requires
   a public GitHub repository, a 40-character commit and the chosen
   `comparator.json` path. A preflight predicts mechanical verification.
   Registration is a separate permanent step. See the
   [binding specification][spec] for the editorial review and public record.

## Verifier snapshot

Checked on 18 December 2026. Recheck the live files before taking action.

- The [minimum release][toolchains] was `v4.35.0-rc2`. This branch clears
  it. Its release lies outside the [guaranteed rendering window][verso],
  so the Challenge page has best-effort rendering.
- The [verifier][verifier] compares isolated exports and checks the solution
  with Lean's kernel. Its [checker revisions][revisions] pin `con-ron`
  from Lean `v4.37.0-rc2` for this toolchain. The [implementation][implementation]
  retries an inconclusive resource-limited run once and treats NanoDa as
  advisory. The older description of a `con-leche` fallback in the
  submission guidance differs from the executable verifier.
- [Production][profiles] normally uses 16 CPUs and 32 GiB with a 19,800-second
  execution budget. A reusable preflight uses the [standard profile][standard].
  A local macOS build cannot certify Linux sandbox behavior, timing, page
  rendering or registry review.

[policy]: https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md
[spec]: https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/docs/specification.md
[template]: https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6
[schema]: https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json
[verifier]: https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/README.md
[toolchains]: https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/toolchains.json
[verso]: https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/verso-toolchains.json
[revisions]: https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/checker-revisions.json
[profiles]: https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/execution-profiles.json
[standard]: https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/verification-profile.json
[workflow]: https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/.github/workflows/submission.yml
[implementation]: https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/scripts/verify_submission.py

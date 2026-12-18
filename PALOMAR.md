# Palomar preparation on Lean 4.35

**Local draft only.** Nothing has been submitted, registered or published
through Palomar. The [licence file](LICENSE) is a placeholder. Two human
names and the licence identifier in [formalization.yaml](formalization.yaml)
remain placeholders. The local build and export checks are in progress.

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
lake env lean Check.lean
lake env lean CheckTradeoff.lean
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

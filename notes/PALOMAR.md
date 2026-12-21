# Registering with the Palomar Registry

> **Historical working note.** Kept for the record only. File paths, section numbers and status remarks in it refer to earlier layouts of the repository and paper and are not maintained. The current status is in the [README](../README.md) and [docs/TRUST.md](../docs/TRUST.md).

**Historical checklist, 17 December 2026.** The table describes the companion-only checkout at `a25633d`. The Lean 4.28 release now builds the main and companion games and Appendix B. A separate local branch `phase3/palomar` uses Lean 4.35.0-rc3 and a pinned upstream dependency. It has the module headers, challenge, solution, comparator configuration and draft metadata. The author, maintainer and licence fields need human decisions. The upstream licensing issue also remains open. Nothing has been submitted. Registration is permanent and requires an explicit decision by the human author.

Everything below about Palomar was read on 2026-12-17 from its own documents. The rules are young and its documents disagree in places; re-read before acting.

- Submitter standard: https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md (the specification in `docs/specification.md` of the same repository says it is the binding version)
- Verifier: https://github.com/PalomarRegistry/PalomarSubmission (README, `toolchains.json`, `scripts/verify_submission.py`)
- Template: https://github.com/PalomarRegistry/PalomarTemplate
- Site: https://palomar-registry.org/how-to-submit , `/about` , `/statement`
- Agent protocol: https://submit.palomar-registry.org/llms.txt
- Metadata schema: https://github.com/mathlib-initiative/formalization.yaml (v0.4)

## What Palomar is

A registry of Lean-verified mathematics, not a journal. It "does not accept, approve, or endorse a result". It re-checks the proof mechanically, has a language model review the statement and the metadata, and, if the submitter then chooses, publishes a permanent record with an identifier `PALOMAR-YYYY-MM-DD-NNNNNN`. AI-generated work is explicitly welcome if disclosed. Authors and responsible maintainers must be humans.

## Requirements and status at the time of the checklist

| # | Requirement | Here | Met? |
|---|---|---|---|
| 1 | Public GitHub repository, submitted as `owner/name` plus a full 40-character commit SHA | `jalex-stark/connes-explicit-separation` | yes |
| 2 | `lean-toolchain` is `leanprover/lean4:<version>` at or above the minimum in the verifier's `toolchains.json`, currently `v4.35.0-rc2`. Challenge pages are guaranteed to render only for v4.36.0, v4.37.0-rc2, v4.37.0 | Lean v4.28.0 | **no** |
| 3 | If Mathlib is used, the project toolchain equals the toolchain of the pinned Mathlib revision | v4.28.0 on both | yes, but moot until 2 is fixed |
| 4 | Every `.lean` file in the repository starts with `module` (the Lean module system), including unused files and vendored code | The 101 third-party files and 52 of the `Connes` files use the module system (in 90 of them a credit comment precedes the `module` line; check whether the rule is literal about the first line). The other 429 `Connes` files, the 7 `LeanMipstar` files, `Check.lean` and the files under `unbuilt/` do not | **no** |
| 5 | Every `.lean` file has at most 10,000 lines | Largest is `Connes/RootSOS/Table.lean`, 9,400 lines | yes |
| 6 | `lakefile.toml` or `lakefile.lean`, and `lake-manifest.json`, committed; no submodules, no Git LFS, no compiled artifacts, repository at most 500 MiB | present; about 20 MiB | yes |
| 7 | Dependencies of the proof: Mathlib, or any public GitHub repository pinned by full SHA in the manifest, or local path dependencies inside the checkout | Mathlib only; third-party code is vendored inside the checkout (`third_party/gao-yu-zhi/`, a second source directory of the same package) | allowed, but see "The Gao–Yu–Zhi code" |
| 8 | `Challenge.lean`: the theorem statements with `sorry`, importing only Lean core and Mathlib. Any project-specific definition the statement uses must be written in the Challenge itself. Hard cap 1,000 lines and 100 KiB; a warning above 300 lines | does not exist | **no** |
| 9 | `Solution.lean`: declarations with the same fully qualified names and identical types; every constant the statement uses must be identical, bodies included, on both sides | does not exist | **no** |
| 10 | `comparator.json` with `challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms` | does not exist | **no** |
| 11 | Axioms limited to `propext`, `Quot.sound`, `Classical.choice`; no `sorry`, no `native_decide` | exactly these three for `Clip57.separation` in the fresh-clone build (see `logs/`); no `sorry` or `native_decide` in the built sources. The three-question theorem is not built here | yes for what is built |
| 12 | Exactly one root licence file with the complete text of an accepted licence (MIT, Apache-2.0, BSD, GPL family, CC0, CC-BY, CC-BY-SA, CC-BY-NC and others; not NoDerivatives, not custom text), equal to `project.license` in the metadata | `LICENSE` is a placeholder | **no** |
| 13 | `formalization.yaml` (schema v0.4) with the required fields listed below | does not exist; a draft is below | **no** |
| 14 | Verification budget: 5.5 hours in total on 16 CPUs and 32 GiB, including a replay of the proof by a second kernel (con-ron, up to one hour, with con-leche as fallback) | The fresh-clone build here took about an hour on one core (see `logs/`). The second-kernel replay has not been tried | probably; untested |
| 15 | A plain-language account, across README, Challenge docstrings and metadata, of each theorem, every mismatch and limitation, the sources, what is original, related formalizations, how it was produced including AI and human review, and the licence | README, `paper/`, `REVIEW.md` | mostly; to be finished with the metadata |
| 16 | Research interest: the review must judge that the result "could plausibly warrant a research paper or a serious research note". A score below the bar is a rejection with no appeal | an explicit three-question game for `C_qa ≠ C_qc` | a judgement call by the reviewer |

## The work that remains, in order

### 1. Port to a current Lean (the large item)

The development is on Lean 4.28 and Mathlib v4.28.0. Palomar's minimum is v4.35.0-rc2.

The natural target is **Lean v4.35.0-rc3 with Mathlib commit `16efc2c756299924184fe015f6384ad6538d42c7`**, because that is exactly what Gao–Yu–Zhi's formalization pins. On that toolchain the port in `third_party/gao-yu-zhi/` becomes unnecessary: their repository can be used directly as a Lake dependency pinned by SHA, which is the route Palomar's policy provides for third-party code, and only our own adaptations stay in this repository. The cost is that v4.35.0-rc3 is outside the versions for which rendering of the Challenge page is guaranteed (a render failure postpones registration; it is not a rejection). The alternative, v4.37.0, keeps the vendored port and means porting their files forward as well.

What the port involves:

1. Change `lean-toolchain` and the Mathlib pin, run `lake update` in this repository only, fetch the cache.
2. Add `module` as the first line of the 436 built files that lack it (and remove or convert `unbuilt/`, since the rule covers every `.lean` file in the repository), turn their imports into `public import`, and wrap their contents in `@[expose] public section` so that definitions stay visible across modules. This step is mechanical.
3. Fix what breaks across seven Lean releases and the matching Mathlib changes: renamed lemmas, changed `simp` behaviour, and the heartbeat and recursion limits around the large `decide +kernel` proofs. This step is not mechanical and its size is unknown until it is tried. Expect it to dominate.
4. Replace the 89 ported modules in `third_party/gao-yu-zhi/GaoYuZhi/` by a `[[require]]` of their repository at commit `714041680d5a7125d0f475d63241e433fce65713`, and rewrite `GaoYuZhi/Interface.lean` to import their modules under their own names (it re-exports six of them; `Connes/GyzInterface.lean` lists the results used). Two things stand in the way and need work: the port's 89 files were trimmed and in places rewired to use `MatrixKit`, so their upstream counterparts pull in more of upstream than 89 files; and `MatrixKit` (11 modules) is derived from their code but is not in their repository, so it would stay vendored here.
5. Rebuild from a fresh clone and compare the printed statements and axioms with `logs/`.

### 2. Write `Challenge.lean`

The Challenge may import only Mathlib, so it must contain the definitions that give the theorem its meaning. From `LeanMipstar/Game/Defs.lean` (216 lines) that is: `Game`, `QStrategy` and its correlation, `CoStrategy` and its correlation, `Game.winProb`, `Game.qValue`, `Game.coValue`, `CGame` and `CGame.toGame`. They must be repeated word for word, in the same namespace, with docstrings, and the proof library must use those same definitions.

The statement should not need the game's table. Recommended form:

```lean
theorem MIPStar.Connes.three_question_separation :
    ∃ G : CGame, G.IsValid ∧ G.nX = 3 ∧ G.nY = 3 ∧ G.nA = 61 ∧ G.nB = 58 ∧
      G.coValue = 1 ∧ G.qValue ≤ 1 - (1/2 : ℝ)^590 := sorry

theorem MIPStar.Connes.two_questions_do_not_suffice :
    ∀ D : CGame, D.coValue = 1 → D.qValue < 1 → 3 ≤ D.nX ∧ 3 ≤ D.nY := sorry

theorem MIPStar.Connes.small_answer_separation :
    ∃ G : CGame, G.nX = 150 ∧ G.nY = 86 ∧ G.nA = 3 ∧ G.nB = 2 ∧
      G.coValue = 1 ∧ G.qValue ≤ 1 - (1/2 : ℝ)^1235 := sorry
```

These follow from `Double.First.closed`, `Binary.necessary` and `Clip57.separation` with `Clip57.sizes`. `IsValid` (defined in a module of the private project that is not included here) would also have to be restated, or dropped from the statement. An existential statement says less than exhibiting the table; the README and the metadata must say that the witness is the game in `data/double_table.txt` and that the Lean proof constructs exactly that game. Only the third statement can be registered from this repository as it stands, because only `Clip57.separation` is built here. The first two need the three-question proof packaged the same way first (see `README.md`, known gaps). Whether to wait for that or register the companion theorem first is the author's choice.

The reviewer's "definition fidelity" pass will read these definitions. The points it is likely to probe: that `qValue` allows arbitrary finite dimensions, arbitrary states and general measurements; that `coValue` is the commuting-operator supremum on a possibly infinite-dimensional Hilbert space; and how a `CGame` with zero total weight is treated.

### 3. Choose a licence

One root `LICENSE` with the full text of an accepted licence. Apache-2.0 matches Mathlib. See the next section for why this decision is tied to the third-party code.

### 4. Write `formalization.yaml`, `Solution.lean`, `comparator.json`

Draft metadata (placeholders in capitals; authors and maintainers must be people):

```yaml
version: "v0.4"
project:
  name: "An explicit three-question nonlocal game separating commuting from finite-dimensional quantum correlations"
  description: >-
    Lean 4 proof that an explicit two-player game with 3 questions per player
    and 61 x 58 answers has commuting-operator value 1 and value at most
    1 - 2^-590 over all finite-dimensional tensor-product strategies; that no
    game with two questions for either player has commuting value 1 and
    finite-dimensional value below 1; and that an explicit game with 150 x 86
    questions and 3 x 2 answers has commuting value 1 and finite-dimensional
    value at most 1 - 2^-1235. The separation C_qa != C_qc itself is due to Ji,
    Natarajan, Vidick, Wright and Yuen; the smallest earlier explicit game
    with a stated gap known to us is Gao, Yu and Zhi's, with 1,417,152 x
    1,889,684 questions and gap 2^-2^50003. Proofs and text were produced by
    AI systems; see automation and review.
  authors: ["AUTHOR_NAME"]
  responsible_maintainers: ["AUTHOR_NAME"]
  license: "LICENSE_SPDX_ID"
classification:
  arxiv: ["quant-ph", "math.OA"]
  msc2020: ["81P40", "46L10", "20F05"]
sources:
  - title: "Three questions and a sign that matrices cannot see"
    type: "original-proof"
    relationship: "other"
    location: "paper/PAPER.md in this repository"
    note: "AI-written draft, not peer reviewed."
  - title: "An Explicit Counterexample to Tsirelson's Problem via a Linear System Game"
    authors: ["Minbo Gao", "Tianshi Yu", "Lihong Zhi"]
    id: "arXiv:2610.10248"
    type: "paper"
    relationship: "background"
    author_endorsement: "not-contacted"
  - title: "Spectral gap, internality of relative commutants, and non-hyperlinear groups"
    authors: ["Vadim Alekseev", "Jihao Liu", "Andreas Thom"]
    id: "arXiv:2609.37761"
    type: "paper"
    relationship: "background"
    author_endorsement: "not-contacted"
  - title: "MIP* = RE"
    authors: ["Zhengfeng Ji", "Anand Natarajan", "Thomas Vidick", "John Wright", "Henry Yuen"]
    id: "arXiv:2001.04383"
    type: "paper"
    relationship: "background"
related_formalizations:
  - id: "https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization"
    relationship: "builds-on"
    note: "Analysis lemmas are used through a single interface module; see third_party/gao-yu-zhi."
status:
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: ["propext", "Quot.sound", "Classical.choice"]
automation:
  methods:
    - method: "autonomous"
      models: ["(AI model)"]
      framework: "AI coding agent"
      tool_setup: "Found the construction, wrote all Lean proofs and the first draft of the paper."
    - method: "agent"
      models: ["(second AI model)"]
      framework: "AI coding agent"
      tool_setup: "Orchestration, independent rebuild and audit, review of the paper, packaging."
review:
  status: "agent-reviewed"
  notes: "Reviewed by AI systems only. Not yet reviewed by a human. See REVIEW.md."
```

The origin rule is strict: with a source of type `original-proof`, every other source must have relationship `background` or `other`. The classification codes must come from the verifier's own taxonomy files; check them there.

`comparator.json`:

```json
{
  "challenge_module": "Challenge",
  "solution_module": "Solution",
  "theorem_names": [
    "MIPStar.Connes.three_question_separation",
    "MIPStar.Connes.two_questions_do_not_suffice",
    "MIPStar.Connes.small_answer_separation"
  ],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
}
```

### 5. Preflight, submit, read the review, decide

1. Run Palomar's reusable workflow `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml` pinned to a full commit, with `mode: full` and `execution_profile: palomar-standard-v1`. A local `lake build` is not equivalent: Palomar builds without network, compiles the Challenge outside the project, and replays the proof in a second kernel.
2. Submit at https://submit.palomar-registry.org with the repository, the full commit SHA, the path of `comparator.json`, and the declared relationship ("I am a responsible author or maintainer"). The human author signs in; an agent must not drive that sign-in. Keep the status link private.
3. The mechanical run is public from the start. The language-model review is private to the submitter and ends in `neutral`, `revision_required` or `rejected`.
4. Registration is a separate step taken after reading the review. It is permanent, publishes the review's findings, and copies the repository and its dependencies into Palomar's public archive. An agent must not register without the author's explicit instruction.
5. Repeated submissions are rate-limited with a wait that doubles, so do not use submission as a test loop.

## The Gao–Yu–Zhi code

89 modules under `third_party/gao-yu-zhi/` are a port of files from their public formalization, which has no licence, and 11 more (`MatrixKit`) were rewritten from such files by an AI agent and share many lines with them. That raises two problems for Palomar specifically.

- The root licence file is declared to cover "the submitted repository snapshot", and registration archives that snapshot publicly. Declaring a licence over their code is not ours to do.
- Palomar's own route for third-party code is a pinned public GitHub dependency, which is archived as a dependency and is not covered by our licence declaration.

So the clean path is the one in step 1 above: move to their toolchain and depend on their repository instead of vendoring a port. That path does not dispose of `MatrixKit`, which would remain in the snapshot our licence file covers; it would need either their permission or a rewrite that is independent of their text. Asking them to add a licence would settle the matter for every route; that means contacting them, which has not been done.

## Whether to register before an independent audit

Palomar's mechanical check is itself an independent rebuild and a second-kernel replay, which is more than the three-question theorem has had so far. What it does not do is have a person compare the formal statement with the claim. The definitions in `Challenge.lean` are short enough for the author to read in full before submitting, and that reading is the real remaining check.

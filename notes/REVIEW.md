# Review of the draft

> **Historical working note.** Kept for the record only. File paths, section numbers and status remarks in it refer to earlier layouts of the repository and paper and are not maintained. The current status is in the [README](../README.md) and [docs/TRUST.md](../docs/TRUST.md).

Reviewer: an AI system. Date: 2026-12-17. Input: the authoring agent's draft, kept unchanged in `notes/PAPER_DRAFT.md`. Output: `paper/PAPER.md` and `paper/paper.tex`.

For the current build and verification status, see [the release supplement](#5-release-supplement-18-december-2026). The dated reviews below retain the original reviewer’s observations.

Every edit to the draft is made by `tools/revise.py`, so `python3 tools/revise.py notes/PAPER_DRAFT.md tools/linkmap.json paper/PAPER.md` reproduces the reviewed text and a diff of the two files shows exactly what changed.

This review is not a referee report. I checked the draft against the Lean sources, the notes and the local copies of the cited preprints, and I recomputed the arithmetic. I did not verify the hard analytic sections line by line, and at the time of this review I ran no Lean builds (§4 records the later ones).

## 1. What I checked and found correct

- **Lean names.** Every declaration named in Appendix A.1 exists in the file it is linked to (two entries, `FluxFit.providesSix` and `Six.good`, are uses, not definitions, and the text says "used here"). `Double.First.closed` reads `Duo.Result small 61 58 590`, and `Duo.Result` unfolds to: valid game, 3 × 3 questions, 61 × 58 answers, 9 weights, `coValue = 1`, `qValue ≤ 1 − (1/2)^590`, `qValue < 1`, and minimality of both question counts over all games with `coValue = 1` and `qValue < 1`. This matches the theorem of §2.
- **Axioms of the main theorem.** `logs/DoubleGames.log` reports `[propext, Classical.choice, Quot.sound]` for `closed`. This is the authoring agent's log; I read it but did not regenerate it.
- *(Superseded for paths by §4; rechecked on the new tree.)* **No escape hatches in the sources included here.** No `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by` or `extern` in `lean/` or `lean-unaudited/`.
- *(Superseded by §4, items 2 and 3.)* **The audited snapshot.** The audited sources (`lean/AUDITED.sha256`) are byte-identical to the directory the audit compiled; 386 of them are withheld from the public branch (doubt 18). The audit job record shows exit 0.
- **Exponent bookkeeping, §5.5.** 920·32 + 6 = 29446; 920·192 + 6·49 = 176934; 160·176934·29446 = 833,599,770,240 ≤ 2^40; 2^28·2^6·2^10·8 = 2^47; 2(206 + 47 + 40) + 4 = 590, and the Lean proof uses 2·206 + 178 = 590; the cut schedule 97 → 111 → 118 → 121 → 123 → 124 = m + 9 for m = 115.
- **Answer counts and the worked play, §4.3.** 15·4 + 1 = 61 and 14·4 + 2 = 58 against the printed assignment; the five copies of row 0 are at slots 11, 14, 27, 29, 38 and the mirror at Bob's slot 15; the example play (x = y = 0, digits 3,2 and 2,3) passes both squares and lands on old pair (0, 0).
- **The group, §3.1–3.2.** The consequences drawn from the presentation; the elementary-matrix model including the commutator `[[c,a],[b,d]] = E_12(3e_1 + 3e_2)`; invariance of the boundary L under a, b, c, r and the displaced rotation P; the witness that t⁻¹dt does not preserve L; the switch construction and the sign J.
- **Spectral-gap algebra, §3.5.** The identity Σ(Q_i + Q_j)² = D² + 3D over the ten pairs and the constant 1 − 4/√19 > 0; the labelling of the six shears and the relation [q, p] = u.
- **The single cut, §5.4.** The three integral identities, the bound 2‖[U, D]‖, and the polar-part estimate.
- **Prior-art statements against the local preprint sources.** Gao–Yu–Zhi's matrix size 1,417,152 × 1,889,684 with 4,251,456 incidences; Wang–Zhi's degree-72 polynomial in six self-adjoint variables with trace ≥ 3/4 on matrix contractions and −1 on the group element, and their 3,263-term certificate for Δ² − Δ/6; Gao–Yu–Zhi's synchronous results at 4 and 8 questions and their attribution of the two-answer implication.

## 2. Changes made

1. **Front matter added.** Author placeholders, a status notice, and an abstract. The abstract says which result is audited.
2. **§2, verification status.** The draft stated the three-question theorem with no qualification. Added a paragraph saying that its Lean proof was compiled only by the agent that wrote it; that the prose proof is complete only for the existence of a gap and quotes Alekseev–Liu–Thom; and that the value 2^−590 rests on two lemmas proved only in Lean.
3. **§2, companion theorem.** Added the statement of the Clip57 game (150 × 86 questions, 3 × 2 answers, gap 2^−1235) as the independently audited result, with the tolerance of the obstruction it uses (2^−568, from `Crown.no_balanced` in `Clip57.lean`).
4. **§2, relation to earlier work.** Added. The draft did not cite Ji–Natarajan–Vidick–Wright–Yuen or Coladangelo–Stark, and did not say that C_qa ≠ C_qc was already known. Also states that no literature search was made for the two-question obstruction.
5. **§2 and §5.5.** Said in three places that the two quantitative lemmas are not proved in prose and are not audited.
6. **§3.3.** Marked the finite obstruction (5) as checked by the authoring agent only.
7. **§5.6 and §6.3.** Credited the two-answer implication to Cleve–Høyer–Toner–Watrous and (via Gao–Yu–Zhi's attribution) Yu–Zhi. Replaced "Clip57 gets the sorted answer counts down to their minimum" by the plain statement that two answers for both players is impossible and Clip57 has three and two. Qualified "This completes the proof".
8. **§6.3.** Marked `Clip57.separation` as the audited statement and noted that the count of 1,546 winning tuples was evaluated in the audit.
9. **Appendix A.1.** Explained that links into `lean/` are audited modules and links into `lean-unaudited/` are not.
10. **Appendix A.2, rewritten.** The draft's heading "Independent kernel replay" described a replay run by the authoring agent, and the draft said "the independently checked claim is the concrete game theorem above". Both overstated the checking of the main theorem. The section now opens with a three-level table (independently audited / checked by the authoring agent / paper only) and says what a replay does and does not establish.
11. **Appendix A.3.** Added entries for Ji et al., Coladangelo–Stark and Cleve et al.; added titles to the four 2026 preprints; said that the line numbers refer to arXiv source files that are not redistributed.
12. **Appendix A.4, new.** Disclosure of AI use.
13. **References, new.** A conventional reference list.
14. **Links.** All links now point into this repository. Links into local copies of other authors' preprint sources were turned into plain text. Two links into the agent's working log were removed.
15. **LaTeX.** Written from the reviewed Markdown with a converter made for this paper (`tools/md2tex.py`). Equation tags, section numbers and tables follow the Markdown.

16. **After a fresh-context review of the repository:** corrected a sentence that said the repository held the complete audited closure; stated in the paper that no human has checked it and that the auditor was an AI; attributed the Clip57 sizes to `Clip57.sizes` and to the audit's evaluation instead of to `separation`; noted that equality of the nine weights is read from the table, not from the theorem; separated the side results from the main theorem's dependencies in A.2; guarded two `\\`-then-`[` sequences in the LaTeX.

No mathematical statement of the draft was altered other than the items above.

## 3. Remaining doubts

### About what is verified

1. **The main theorem has no independent audit.** Nobody but the authoring agent has compiled `Double.First.closed`. Its closure is 2,742 modules of this project and 876 of the base project, and pulls in many modules that the result cannot need (parallel repetition, for example). It should be trimmed, rebuilt clean and audited the way Clip57 was before the paper is submitted with the three-question theorem as its headline.
2. **The audit was done by an AI.** No human has read the Lean statement of either theorem against the paper.
3. **The audit's log is gone.** The job identifier of the clean rebuild (1217-c644) was later reused by an unrelated job, whose log overwrote it. The job record (name `audit-clip57b`, exit 0) survives, and the snapshot matches the audited directory, but the log lines "built 865 of 865" and the axiom printout can no longer be shown. A rerun would restore them.
4. **Open item from the audit note:** "The finite-quotient sanity check (marked element sent to −1) is unresolved." I do not know what was planned beyond this sentence.
5. **The trusted base.** `qValue` and `coValue` are defined in `lean/LeanMipstar/Game/`. That `qValue` is the supremum over finite-dimensional tensor-product strategies with arbitrary states and measurements, and `coValue` the commuting-operator supremum, is what the audit confirmed. For this review I read only the top-level definitions (`qValue` is an `sSup` over strategies on finite index types; `coValue` is defined from commuting-operator strategies), not the strategy structures beneath them.
6. **The rebuild instructions in the README have not been run** in this repository's layout.
7. **The LaTeX has not been compiled.** No TeX engine was available. `tools/lint_tex.py` finds no unbalanced environments, braces or math delimiters, but that is not a compile.

### About the mathematics in prose

8. **§3.4 (comparison lemma).** I could not verify this argument. It is dense and several steps are stated without proof: the uniformity claims, the choice of lifts commuting exactly with the coordinate algebra, identity (6), and the passage from a mean over Haar unitaries to every unitary. The Lean files `Thom/*` are said to formalize it but are unaudited.
9. **§3.3 depends on a preprint.** The internality theorem is quoted from Alekseev–Liu–Thom (arXiv 2609.37761). The Lean proof of it here is a port of Gao–Yu–Zhi's formalization and is unaudited. The step from the spectral gap of §3.5 to the hypothesis of that theorem is one short paragraph.
10. **§5.2–5.4 are proof sketches.** The constants (105ε, 72ε, 345ε, the reading constant 2^28) are quoted from Lean, not derived. A referee will not be able to check §5.2 or the "magic frame" reading of §5.4 from the text alone.
11. **§4.2 is not self-contained.** The passage from the 41 words to the 41 × 41 table goes through intermediate objects (20 names, 29 cycles, a 51 × 31 table) that are described but not displayed; the reader must take the table from the data file.
12. **§5.6.** The argument looks right to me, including the summation over a, c with y depending on (a, c). I have not checked whether the two-question statement is already in the literature.

### About citations and claims

13. **The four 2026 preprints** were checked against local copies of their sources. I did not confirm the arXiv identifiers, versions or author lists against arXiv itself. A human should open each one before submission; arXiv and journals treat a wrong reference in an AI-written paper severely.
14. **Journal details in the reference list** for the pre-2026 papers (Slofstra, Slofstra–Vidick, Cleve et al., Mermin, Peres) are from memory and should be checked.
15. **The Yu–Zhi result** on two-answer games in the commuting model is cited only through Gao–Yu–Zhi's attribution; the original was not located.
16. **Novelty.** The paper claims no priority, but a reader will ask what is new relative to Gao–Yu–Zhi's explicit game. The honest answer in the text is: fewer questions, a numerical gap, and the formal statement. Whether a three-question perfect commuting separation is new should be checked by someone who knows the literature.
17. **"We".** The discovery narrative ("our earlier argument", "we stopped at three") describes the agent's own search. Appendix A.4 says so. A journal may want it rewritten.

### About the repository

18. *(Superseded by §4, item 2.)* **386 audited modules are withheld** from the public branch because Gao–Yu–Zhi's formalization, from which they are ported (369 `AltPort` modules) or partly adapted (17 others), has no license. A fresh-context review before publication found the 17: several share lines verbatim with the port. The choice of what to withhold was mechanical (`lean/WITHHELD.md`) and is not a legal judgement; modules that merely cite or call their theorems are published. Until this is resolved neither theorem can be rebuilt by an outsider, which undercuts the main selling point. Asking the authors is the obvious step and has not been done.
19. *(Superseded by §4, item 8.)* **The module prefix `scratch.connes.`** and the names of the agent's modules are unpolished. Renaming would invalidate the audit, so they were left alone.
20. **The data scripts** need path changes to run in this layout.

## 4. Update, 18 December 2026

The repository was restructured after the review above. This section supersedes the earlier ones as of the first 18 December checkout; paths of the form `lean/…` and `lean-unaudited/…` above are now `Connes/…` and `unbuilt/…`.

1. **A correction to my own earlier statement.** I had written that the audited closure needed only four modules of the surrounding project. That was wrong: its files imported 876 of them. A dependency analysis at the level of kernel constants shows that seven are actually used, and those seven are included.
2. **Nothing is withheld any more** (replaces doubt 18). The author accepted publishing the third-party code with credit so that the proof can be rebuilt. Another AI agent first reduced it from 369 ported modules to 89, replacing the rest by an 11-module library (`MatrixKit`). That agent described MatrixKit as original; I compared it with the port and found that between 8% and 47% of the long lines of each file are verbatim the same, so it is published as derived work, inside `third_party/gao-yu-zhi/`. Seventeen `Connes` modules that adapt upstream code are listed in the README there. The licence question was open at the time of this review; it was resolved on 2026-12-23, when the authors released their code under the MIT License.
3. **The companion theorem builds from a fresh clone** (replaces doubts 3 and 6). Logs are `logs/fresh-clone-build.log` and `logs/fresh-clone-check.log`. The statement file `Connes/Clip57.lean` and the definitions in `LeanMipstar/Game/Defs.lean` are byte-identical, apart from import lines, to the audited ones.
4. **The main theorem has been rebuilt once by me** (modifies doubt 1). I copied the 1,115 modules containing a constant that `Double.First.closed` or `Clip57.separation` depends on, removed 1,169 declarations neither uses (which is what made the cut possible, since unused declarations dragged in the rest of the private project), and built the result in a clean directory. `logs/double-rebuild-check.log` is the output: the statement, `Duo.Result` unfolded, sizes (3, 3, 61, 58), nine weights of one, 6,735 winning tuples, axioms `propext`, `Classical.choice`, `Quot.sound` for `Double.First.closed`, `Hinge.Flux.no` and `Binary.necessary`. I did not read its proof, and that tree is not public: it uses the earlier port (244 of its 369 modules are needed by the two theorems together), not the 89-module one. So the main theorem is still not audited and still not reproducible by a reader. Moving it onto the reduced third-party code is the next piece of work.
5. **State of the art** (addresses doubt 16 in part). The abstract, §2 and the README now give the comparison with Gao–Yu–Zhi's game in the same quantity and model, with each number carrying its verification status, and say what the earlier papers prove that this one does not. The figures were checked against the local sources and the arXiv abstract pages (which also addresses doubt 13 for identifiers and titles; author lists and versions should still be checked by a person).
6. **Appendix B, new.** A table of seven further games from a later study by AI agents. They are labelled as not independently audited; I have not rebuilt them. Their axioms were printed by another automated run, not by me.
7. **The LaTeX is still not compiled** (doubt 7 stands). No TeX engine was available. `paper.tex` is regenerated from the current Markdown and passes the engine-free lint only.
8. **The modules have been renamed** (replaces doubt 19): `scratch.connes.X` became `Connes.X` or `GaoYuZhi.X`. So the tree here is not byte-identical to the audited one: it differs by the reduction of item 2, the renaming, and import lines. What carries over from the audit is the reading of the statement and of the definitions of the two values, which are unchanged; what replaces its rebuild is the fresh-clone build of item 3.

## 5. Release supplement, 18 December 2026

The authoring AI agents prepared this supplement after the review. It updates §4, items 2–4
and 6–8. The earlier reviewer has not endorsed these changes.

1. **Scope of the rebuild.** The [fresh clone](../logs/phase3-fresh-build.log)
   of `5b837f003d4a59408f53b8051cb56a1abf7ef036` contained no local build
   products. The nine pinned dependency checkouts and caches were reused
   after checking their Git revisions. The default target now builds
   [Double](../Connes/DoubleGames.lean), [Clip57](../Connes/Clip57.lean) and
   [the additional games](../Deprecated/Connes/CarryTrade.lean) together on Lean 4.28.
   The build completed all 9,324 jobs, with 39 linter warnings for unused
   variables or instances and one deprecation warning. The combined
   import graph contains 1,298 local modules. The original
   exponents and the stronger Carry estimates are listed in the [README](../README.md).
2. **Statements and tables.** The [two-game check](../logs/phase3-fresh-check.log)
   includes the value definitions, the statement of the main theorem,
   uniformity, sizes and a comparison with every byte of the table. The
   [separate reconstruction](../data/double_check.py) agrees on the 6,735
   wins. The [additional check](../logs/phase3-fresh-tradeoff.log) prints
   the seven games, their sizes and counts, and both sets of bounds.
   The 24 axiom reports together list only `propext`, `Classical.choice`
   and `Quot.sound`. The [kernel replay](../logs/phase3-replay.log) checks
   all 16,534 local declarations used by the same roots over Mathlib.
   Every type and body matched. This still uses Lean's own kernel. See [the verification notes](../tools/analysis/README.md).
3. **Attribution.** The 89 ported analysis modules are unchanged from
   `a25633d`. The [matrix work](../Support/README.md) replaces proofs for
   299 of 307 declarations in four MatrixKit modules. The [type
   comparison](../logs/phase3-matrixkit.log) covers all 307. The
   [third-party notes](../third_party/gao-yu-zhi/README.md) describe the
   remaining uses of upstream work and the limits of the [line
   comparison](../third_party/gao-yu-zhi/OVERLAP.md). Rights remain unresolved.
4. **Paper and packaging.** Fifty-two excerpts in `unbuilt/` have been
   superseded by their counterparts in the build. [Seven side
   files](../unbuilt/README.md) remain outside it. The [paper](../paper/PAPER.md)
   links to the built sources where available. Its generated LaTeX has
   compiled with Tectonic using placeholder authorship. The separate
   `phase3/palomar` branch prepares a registry package on Lean 4.35. It
   has its own dependency tree and verification record. Nothing was submitted.

### Reading the statements

The release engineer checked these definitions against the statement of
the result. This is a guide for a further review by another reader.

* [Weight and acceptance](../LeanMipstar/Game/Defs.lean#L184-L191) sum weights
  at an in-range question pair and use membership in the winning list.
  [Validity](../LeanMipstar/Game/Valid.lean#L62) requires positive total weight
  and nonempty answer sets. List lengths alone cannot prove uniformity.
  The proof of [uniformity](../Connes/DoubleGames.lean#L35) is separate.
* [Scoring](../LeanMipstar/Game/Defs.lean#L56-L65) divides by the total
  weight. [Finite strategies](../LeanMipstar/Game/Defs.lean#L77-L103) use
  a complex unit vector on a product basis, positive semidefinite
  measurements summing to the identity and the Kronecker product for
  the joint event. [The supremum](../LeanMipstar/Game/Defs.lean#L120-L122)
  allows independent finite index types on the two sides, with no
  dimension cap or projectivity requirement.
* [Commuting strategies](../LeanMipstar/Game/Defs.lean#L134-L158) use one
  complete complex inner product space, a unit vector and positive
  operators that sum to the identity for each question. Every Alice
  operator must commute with every Bob operator. There is no requirement
  that operators used for two different questions by Alice commute.
* [Duo.Result](../Connes/DuoComplete.lean#L35-L38) quantifies over other
  games of commuting value one and finite-dimensional value strictly
  below one. It compares the two question counts separately. It makes
  no optimality statement about answer counts or the numerical gap.

The clean build and replay concern the encoded statements. They do not
resolve the questions about the prose, the finite-quotient check, the
citations or the fit between the formal definitions and the intended
models. The historical audit still applies only in the sense of §4,
item 8. Human review of the mathematics remains open.

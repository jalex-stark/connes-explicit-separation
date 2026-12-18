# Submission plan

**Nothing has been submitted, posted to arXiv, or sent to anyone.** This file is a plan awaiting the author's decision.

Venue facts below were read from each venue's own pages on 2026-12-17 by an AI research assistant; the URLs are given. Policies change. Re-read the linked page before acting on any of them.

## Recommendation

**Primary: Quantum** (quantum-journal.org), an arXiv-overlay journal.

- Its author instructions list "text production" by a language model among the uses to be declared and set no limit on how much: "If a Large Language Model or other AI model was used in producing the work, the scope of that use needs to be disclosed in the author contribution statement (examples of uses to be declared: as a grammar-checker, for reformatting, for text production, for image production, for bibliographic research, for production of code or calculations). Note that as per the journal's terms and conditions, all authors are fully responsible for the work."
- Scope fits: nonlocal games and Tsirelson's problem are core topics, and the journal accepts work "more rooted in adjacent fields such as mathematics".
- No format or length limit, so the long expository style is acceptable. Code is encouraged under an open-source license.
- No submission fee. On acceptance a voluntary fee (600 EUR, 100 EUR, or a full waiver with no justification needed).
- Risks: the significance bar ("Correct research that incrementally improves a limited technique is below threshold"), and an editor's reaction to a paper whose proofs and text are AI-written. Nothing on the page prohibits it.
- Pages: https://quantum-journal.org/instructions/authors/ , https://quantum-journal.org/about/editorial-policies/ , https://quantum-journal.org/payment/

**Runner-up: CCC 2027** (Computational Complexity Conference, 19–22 July 2027, Seattle; LIPIcs proceedings). Deadline **5 February 2027, 23:59 AoE**.

- The most explicit permission found: "AI use in the ideas or writing of the submission is permitted, and reviewers will not penalize a paper for the fact that AI was used."
- Conditions: "All authors of a paper must be humans." "The authors must certify that they completely understand, and have verified, all the details in the work they are submitting, are capable of answering questions about it, and accept responsibility for the correctness and presentation of the work." Every paper must carry a statement on AI usage. A 25–30 minute video talk is due within a week of the deadline, and the committee may interview an author.
- Risks: the certification of complete personal understanding is a real commitment for a paper of this length; the topic is on the operator-algebra edge of the conference's scope.
- Page: https://computationalcomplexity.org/Archive/2027/cfp.html

**Alongside either: the Palomar Registry** (palomar-registry.org), a registry of Lean-verified mathematics opened in August 2026. It is not a journal. It states that submissions "whether human-generated, AI-generated, or some mixture of both" are welcome, and it checks the Lean proof with independent kernels. It needs a public repository at a fixed commit with `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml`. That packaging has not been done and requires a self-contained build, which the withheld files currently prevent.

### Venues ruled out as the paper stands

| Venue | Why |
|---|---|
| Annals of Formalized Mathematics | Best fit for the artifact, but: "Only human-authored manuscripts are accepted." Viable only if the author rewrites the text or the editors confirm in writing that disclosed AI drafting is acceptable. https://afm.episciences.org/page/publishing-policies |
| ITP 2027 | "ITP papers may not include substantial passages of AI generated text." Also a 16-page limit. https://itp-conference-2027.github.io/call-for/papers.html |
| Forum of Mathematics Sigma / Pi | Cambridge policy: AI use must not have "replaced the role of human critical thinking, judgement and oversight"; "simply declaring AI use does not necessarily mean that AI use is acceptable". |
| STOC 2027, QIP 2027, CPP 2027 | Deadlines passed. |
| Communications in Mathematical Physics, Journal of Automated Reasoning, Journal of Mathematical Physics | Publisher AI policies could not be read in full (login walls) or say only that AI cannot be an author. Not verified as safe for AI-written text. |
| Experimental Mathematics | Taylor & Francis policy lists "Text or code generation without rigorous revision" as not permitted. |

No peer-reviewed venue that explicitly solicits AI-authored mathematics was found. A new journal requiring Lean-verified proofs was announced in October 2026 but has no name, site or submission route yet.

## Decisions the author must make first

1. **Authorship and responsibility.** Every venue requires human authors who take full responsibility. Decide whether you are willing to put your name on this as it stands, and what you will personally verify first. Fill in the bracketed sentence in Appendix A.4.
2. **Whether to wait for an audit of the main theorem.** The three-question result is the headline and is not independently audited (`REVIEW.md`, doubt 1). Its closure has since been trimmed and rebuilt once by a second AI (README, status table), but only in a private tree that uses the older third-party port. Recommended: move its proof onto the reduced third-party code so that the public repository builds it, and audit it, before posting. The alternative is to lead with the audited 150 × 86 game and present the three-question game as checked by its author only, which is what the current text does.
3. **The licence of the upstream formalization.** Both proofs depend on files ported or adapted from Gao–Yu–Zhi's unlicensed formalization. For the companion theorem these are now published, with credit, in `third_party/gao-yu-zhi/` (89 ported modules and an 11-module derived library), so that the proof can be rebuilt; no licence is claimed for them. Before a formal submission either ask them for permission or a licence (this means contacting them, which has not been done), or have the dependency removed. Quantum and Palomar both expect the artifact to be open.
4. **A license** for this repository (the `LICENSE` file is a placeholder).
5. **arXiv category and endorsement.** Quantum needs the paper on arXiv in or cross-listed to quant-ph. Suggested: primary quant-ph, cross-lists math.OA and cs.CC. Since January 2026 arXiv requires, for automatic endorsement, an institutional email and prior arXiv authorship in the domain; otherwise a personal endorsement is needed.
6. **Compile the LaTeX.** `paper/paper.tex` has still not been compiled: no TeX engine was available where it was written. Install one (tectonic is the smallest), compile, and fix whatever the first compile reports.
7. **Check every reference by hand** (`REVIEW.md`, doubts 13–15). arXiv's enforcement against hallucinated references in AI-written papers is strict.
8. **Whether to keep the discovery narrative** in the first person plural.

## Steps for Quantum, once the decisions are made

1. Replace `AUTHOR_NAME`, `AUTHOR_AFFILIATION`, `AUTHOR_EMAIL` in `paper/PAPER.md`, regenerate `paper/paper.tex` with `python3 tools/md2tex.py paper/PAPER.md paper/paper.tex`, and compile.
2. Tag the repository commit that the paper cites, and put the tag in the paper's artifact link (`\repourl` in the preamble of `tools/md2tex.py`).
3. Post to arXiv:
   - Primary category quant-ph; cross-lists math.OA, cs.CC.
   - Title: *Three questions and a sign that matrices cannot see: a guided proof of an explicit separation between finite-dimensional and commuting correlations*.
   - Abstract: the abstract of the paper.
   - Comments field: page count; "Lean 4 formalization at REPOSITORY_URL; proofs and text AI-generated, see Appendix A.4".
   - Suggested MSC classes (check them): 81P40 primary; 46L10, 20F05, 68V20 secondary.
   - License: CC BY 4.0.
   - arXiv requires that significant use of generative AI be reported in the work itself. Appendix A.4 and the status notice do this.
4. Submit through the link on https://quantum-journal.org/instructions/authors/ . Required fields:
   - arXiv identifier of the posted version.
   - One to three topical groups from the journal's list.
   - Author contribution statement (draft below).
   - Optional: a suggested editor and two or three suggested referees. Left to the author.
   - No cover letter is required. A draft is given below in case one is wanted.
5. If accepted, the `quantumarticle` class is encouraged for the final version (not mandatory); choose the fee or the waiver.

## Steps for CCC 2027, if chosen instead or as well

1. As steps 1–3 above. Format: single column, at least 11 pt, 1-inch margins (the current preamble meets this). The first ten pages must make the case, so move the statement, the status and the relation to earlier work ahead of the cartoon.
2. Include the required AI-usage statement (Appendix A.4 serves).
3. The submission server link appears on the call page in January 2027. Submissions are not anonymous and are posted publicly.
4. Prepare the 25–30 minute video talk within a week of the deadline.
5. The call excludes material scheduled for journal publication before 31 July 2027; if submitting to both, check the timing with the programme chair.

## Draft author contribution and AI-use statement

> The construction, all proofs, the Lean 4 formalization and the first draft of this manuscript were produced by an AI agent (OpenAI Codex, model GPT-6.3) working under the direction of the author. A second AI system (Anthropic Claude) orchestrated the work, independently rebuilt and audited the formal proof of the companion theorem (the 150 × 86 game) before its third-party code was reduced, rebuilt the reduced proof, reviewed the manuscript against the formal sources, corrected overstatements, and prepared the LaTeX. AUTHOR_NAME commissioned and supervised the project, [describe what you personally checked], and takes full responsibility for the content. The formal proof of the main three-question theorem has been compiled by the authoring agent but has not been independently audited; Appendix A.2 gives the exact status of each statement. No AI system is listed as an author.

## Draft cover letter (optional for Quantum)

> Dear Editors,
>
> I submit "Three questions and a sign that matrices cannot see" for publication in Quantum.
>
> The paper gives an explicit nonlocal game with three questions per player and 61 × 58 answers whose commuting-operator value is 1 and whose value over finite-dimensional tensor-product strategies is at most 1 − 2^−590, and a second game with 150 × 86 questions and 3 × 2 answers and gap 2^−1235. Both are explicit witnesses for the separation of C_qa from C_qc established by Ji, Natarajan, Vidick, Wright and Yuen, whose game has a constant gap but is not explicit in practice. The smallest explicit game with a stated gap that I know of is the binary linear system game of Gao, Yu and Zhi (arXiv:2610.10248), with 1,417,152 × 1,889,684 questions, 8 × 2 answers and gap at least 2^−2^50003. In the same quantity and the same model, the second game here improves on that in questions, answers and gap; the three-question game goes further in questions (three per player is shown to be the minimum) and in the gap, but uses larger answer sets. The earlier papers prove things this one does not: a constant gap and MIP* = RE; the exact classical value and the binary-linear-system form; the synchronous two-answer case (Gao–Yu–Zhi, arXiv:2612.09484); and a polynomial form of the failure of Connes' embedding conjecture (Wang–Zhi, arXiv:2610.01536). The group used here is a variant of theirs. The statements are formalized in Lean 4 with Mathlib, and the repository is public.
>
> I want to be direct about how the paper was produced. The proofs, the formalization and the text were generated by AI systems under my supervision, as set out in the contribution statement and in Appendix A.4. For that reason the paper separates three levels of assurance (Appendix A.2): one theorem whose formal proof was independently rebuilt and audited, the main theorem whose formal proof has been compiled by the system that wrote it and rebuilt once by a second system but not audited, and expository arguments with no formal counterpart. I would ask referees to weigh the formal statements and their fit with the prose, and I will give referees whatever access to the artifact they need.
>
> The work has not been submitted elsewhere.
>
> Sincerely,
> AUTHOR_NAME
> AUTHOR_AFFILIATION
> AUTHOR_EMAIL

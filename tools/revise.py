#!/usr/bin/env python3
"""Apply the review edits to the agent's draft and write paper/PAPER.md.

Usage: revise.py DRAFT.md LINKMAP.json OUT.md
Kept so that every change to the draft is reproducible; see REVIEW.md.
"""
import json, re, sys
draft, linkmap, out = sys.argv[1:4]
t = open(draft).read()
m = json.load(open(linkmap))

def sub1(old, new):
    global t
    assert t.count(old) == 1, (t.count(old), old[:60])
    t = t.replace(old, new)

# ---------------------------------------------------------------- A.2 rewrite
a2_start = t.index('### A.2. Audit boundary')
a2_end = t.index('### A.3. Sources and attribution')
A2 = r'''### A.2. Audit boundary

Three levels of checking occur in this paper, and they should not be confused.

| Level | What it means | Which statements |
|---|---|---|
| **Independently audited** | A reviewer other than the authoring agent rebuilt the whole import closure from source in a clean directory, read the statement and the definitions it uses, and printed its axioms. | [`Clip57.separation`](LEAN/Clip57.lean) only (§6.3): a 150 × 86 question, 3 × 2 answer game with commuting value one and finite-dimensional value at most \(1-2^{-1235}\). Axioms `propext`, `Classical.choice`, `Quot.sound`. All 865 modules of its closure were rebuilt. The reviewer was an AI system, not a person. |
| **Lean-checked by the authoring agent** | The agent that wrote the proof compiled it with Lean and recorded the logs. No one else has rebuilt it or compared the formal statement with the prose. | The main theorem of §2, `Double.First.closed` (three questions, \(2^{-590}\)), with the parts of its proof that lie outside the audited closure, notably the finite obstruction `Hinge.Flux.no` and the minimality statement `Binary.necessary`. Separately, and not used by the main theorem: the structural route (`ConnesALT.internality`, `Thom.*`) and the count `Clip57.exact_count`. |
| **Paper only** | An argument in prose with no formal counterpart. | The cartoon of §1, the limiting proof of the key lemma in §3.3–3.4, the single-cut argument of §5.4, and all discovery narrative. |

The log of the audit's clean rebuild was later overwritten by an unrelated job. What survives is the job record (exit status 0) and the checksums of the audited sources, so the rebuild should be repeated before it is cited.

Details for the second level, as recorded by the authoring agent:

* **Game theorem.** The [batch log](../logs/c38.txt) for job `1217-251a` records the successful checks of the twenty Double modules, including the final successful retry of `DoubleGames`. The [axiom report](../logs/DoubleGames.log) for `closed` lists only `propext`, `Classical.choice` and `Quot.sound`.
* **Kernel replay (same agent, separate process).** The [root list](../logs/kernel20261217T183145955798/request.json) includes `Double.First.closed` and `Hinge.Flux.no`. The [log](../logs/kernel20261217T183145955798/replay.log) for `1217-3344` records a fresh kernel importing Mathlib, reading 2,018 project object files as data and rechecking 29,482 constants including 24,884 theorems. All 60 selected roots were reached with unchanged type and body. This is the completed replay through batch c38. A later run for a larger collection was interrupted. No claim here depends on its completion. A replay guards against a stale or corrupted object file. It is not a review of what the statement says.
* **Table.** In [double_table.txt](../data/double_table.txt), `W x y 1` gives the nine equal weights and `V x y a b` lists the winning tuples. All indices begin at zero. The [separate reconstruction](../data/double_check.py) was compared with the [Lean export](../logs/DoubleExport.log) on all 31,842 entries, of which 6,735 win. The theorem refers directly to the Lean game. The printed table and the programs that found the placement are convenient ways to inspect it.
* **Structural route.** The [internality proof](../logs/AltInternality.log) was checked in job `1217-7956`, and the normalization work in job `1217-10cf`, whose log is not reproduced. The internality proof uses a compatibility port of Gao–Yu–Zhi's formalization, with their authorship and revision recorded [here](../notes/AltPort/README.md#L3). This attribution is essential. Proving the implications used here does not amount to verifying every result of ALT or Thom.
* **Exposition.** The discovery narrative, the cartoon, the choice of pictures and the short limiting proofs are paper explanations. In particular (4) and the single-cut argument explain *why* there should be a gap. The numerical implication used by `closed` is (5) at the stated tolerance, and the two quantitative lemmas of §5.5 are described here but proved only in Lean. No formal claim of priority, best gap, or fewest answers for a three-question game is intended.

The repository accompanying this paper contains the audited closure except for 386 of its 865 modules, which are ported or adapted from Gao–Yu–Zhi's formalization and are withheld, identified by checksum, until their licensing is settled. For the main theorem it contains the modules cited in this appendix and a checksum manifest of the full closure, which is not yet packaged for an outside rebuild. Until the main theorem has been independently rebuilt and its statement compared with §2 by a human reader, it should be read as a formally checked claim awaiting audit.

'''
t = t[:a2_start] + A2 + t[a2_end:]

# ---------------------------------------------------------------- links
def fix(mo):
    text, target, frag = mo.group(1), mo.group(2), mo.group(3) or ''
    if target.startswith('arxiv/'):
        return text
    if target.startswith('../') or target.startswith('LEAN/'):
        return mo.group(0)
    if target == 'REPORT2.md':
        return text + ' (working log, not reproduced)'
    assert target in m, target
    return '[%s](../%s%s)' % (text, m[target], frag)
t = re.sub(r'\[([^\]]+)\]\(([^)#]+)(#[^)]*)?\)', fix, t)
t = t.replace('LEAN/Clip57.lean', '../lean/scratch/connes/Clip57.lean')

# ---------------------------------------------------------------- front matter
sub1('''*A guided proof of an explicit separation between finite-dimensional and commuting correlations*
''', '''*A guided proof of an explicit separation between finite-dimensional and commuting correlations*

AUTHOR_NAME (AUTHOR_AFFILIATION, AUTHOR_EMAIL)

> **Status of this draft.** The proofs, the Lean development and this text were produced by AI systems under human direction; see the disclosure in Appendix A.4. No human has yet checked the mathematics or the text line by line. One result (the game of §6.3) has been independently audited in Lean, by a second AI system. The main theorem of §2 has been checked in Lean by the agent that wrote it and has **not** yet been independently audited. Appendix A.2 says exactly which statement has which status.

**Abstract.** We describe an explicit two-player nonlocal game with three questions per player, asked uniformly, and 61 and 58 answers, whose commuting-operator value is 1 and whose value over all finite-dimensional tensor-product strategies is at most \\(1-2^{-590}\\). Its perfect commuting correlation therefore lies outside the closure \\(C_{\\rm qa}\\) of the finite-dimensional quantum correlations, which gives an explicit instance of the separation \\(C_{\\rm qa}\\ne C_{\\rm qc}\\) first proved by Ji, Natarajan, Vidick, Wright and Yuen. No game with two questions for either player can have these two properties (§5.6). The game is obtained by nesting two Mermin–Peres magic squares in front of a 41 × 41 table of tests for a finitely presented group in which a central involution cannot survive in approximate matrix models, in the line of recent constructions of Alekseev–Liu–Thom, Gao–Yu–Zhi and Wang–Zhi. The statement is formalized in Lean 4 with Mathlib; that formal proof has so far been compiled only by the AI system that wrote it. A companion game with 150 × 86 questions and 3 × 2 answers and gap \\(2^{-1235}\\) is formalized as well and is the part of the development that has been independently audited. The exposition aims to be a readable human proof; the numerical value of the gap rests on two quantitative lemmas that are proved only in Lean.
''')

# ---------------------------------------------------------------- section 2
sub1('''The question counts are individually minimal for a game with commuting value one and finite-dimensional value strictly below one. No minimality of the answer counts or sharpness of the exponent is asserted.
''', '''The question counts are individually minimal for a game with commuting value one and finite-dimensional value strictly below one (§5.6). No minimality of the answer counts or sharpness of the exponent is asserted.

Here \\(\\omega_{\\rm q}\\) is the supremum of the score over finite-dimensional tensor-product strategies and \\(\\omega_{\\rm qc}\\) the supremum over commuting-operator strategies; both are defined precisely below.

**Verification status.** The formal counterpart of the theorem is `MIPStar.Connes.Double.First.closed`. It has been compiled in Lean by the agent that wrote it, with only the three standard axioms reported, but it has not been independently audited (Appendix A.2). The formal statement records the sizes, nine weight entries and the two values; that the nine weights are equal is read from the exported table. The prose proof in this paper is complete for the *existence* of a gap, given the internality theorem of Alekseev, Liu and Thom, which is quoted and not reproved in prose. The *value* \\(2^{-590}\\) depends on two quantitative lemmas (§5.5) whose proofs are only described here; they exist in Lean alone.

**Companion theorem (independently audited).** There is a game \\(C\\) with 150 questions for Alice, 86 for Bob, three answers for Alice and two for Bob, and at most 424 weighted question pairs, such that
\\[
                  \\omega_{\\rm qc}(C)=1,\\qquad
                  \\omega_{\\rm q}(C)\\le 1-2^{-1235}.
\\]
This is `MIPStar.Connes.Clip57.separation`. Its whole import closure was rebuilt from source and its statement and axioms were examined by a reviewer other than the authoring agent. The sizes are the theorem `Clip57.sizes`; the audit also evaluated the game directly and found exactly 424 pairs, all of weight one, and 1,546 winning tuples. It is discussed in §6.3. It uses the same group and an earlier, weaker form of the finite obstruction (tolerance \\(2^{-568}\\) in place of \\(2^{-206}\\) in (5)), which accounts for the smaller gap.

**Relation to earlier work.** That \\(C_{\\rm qa}\\ne C_{\\rm qc}\\), equivalently that Tsirelson's problem and Connes' embedding problem have negative answers, is the theorem of Ji, Natarajan, Vidick, Wright and Yuen (arXiv:2001.04383), obtained from \\(\\mathrm{MIP}^*=\\mathrm{RE}\\); a separating game can in principle be extracted from that proof but is astronomically large. Explicit and much smaller witnesses, built from groups with spectral gap rather than from complexity theory, are due to Alekseev–Liu–Thom, Gao–Yu–Zhi and Wang–Zhi (Appendix A.3); the group used here is a variant of theirs. Earlier unconditional separations concerned the lower levels of the hierarchy: Slofstra separated \\(C_{\\rm qs}\\) from \\(C_{\\rm qa}\\), and Coladangelo and Stark (arXiv:1804.05116) separated \\(C_{\\rm q}\\) from \\(C_{\\rm qs}\\) with a small explicit correlation. What is added here is the small number of questions, an explicit numerical gap, and a machine-checked statement. We have not made a systematic search of the literature for the two-question obstruction of §5.6 and do not claim it is new.
''')

sub1('''There are two levels of conclusion. The limiting proof using ALT gives a strict separation without a number.''',
     '''There are two levels of conclusion. The limiting proof using ALT gives a strict separation without a number. It is a prose argument and is not what the Lean theorem formalizes.''')
sub1('''quotes the two quantitative lemmas proved in the accompanying Lean files and accounts for the exponent.''',
     '''quotes the two quantitative lemmas proved in the accompanying Lean files, whose proofs are not reproduced in prose, and accounts for the exponent.''')

# ---------------------------------------------------------------- 3.3 status of (5)
sub1('''The proof of (4) explains the obstruction. Taking an ultralimit by itself gives no value of \\(\\theta\\).''',
     '''The proof of (4) explains the obstruction. Taking an ultralimit by itself gives no value of \\(\\theta\\). The finite obstruction is Lean-checked by the authoring agent and not independently audited.''')

# ---------------------------------------------------------------- 5.5 imported lemmas
sub1('''The detailed estimates are imported from the indicated Lean results. They are the substantial extra work behind the **size** of the gap.''',
     '''The detailed estimates are imported from the indicated Lean results; this paper does not contain a prose proof of them, and those Lean results are among the ones not yet independently audited. They are the substantial extra work behind the **size** of the gap.''')

# ---------------------------------------------------------------- 5.6 end
sub1('''even gives a bound in terms of the alphabet and smallest positive weight. This completes the proof of the theorem.''',
     '''even gives a bound in terms of the alphabet and smallest positive weight. For two answers per player the corresponding implication for finite-dimensional strategies is due to Cleve, Høyer, Toner and Watrous, and Gao–Yu–Zhi (arXiv:2612.09484) attribute its extension to the commuting model to Yu and Zhi. This completes the proof of the theorem, with the proviso of §5.5 that the two quantitative lemmas are proved in Lean only.''')

# ---------------------------------------------------------------- 6.3
sub1('''gives commuting value one and finite loss at least \\(2^{-1235}\\).''',
     '''gives commuting value one and finite loss at least \\(2^{-1235}\\). This is the one statement in the paper whose formal proof has been independently audited (Appendix A.2).''')
sub1('''There are [1,546 accepted tuples](../lean-unaudited/scratch/connes/Clip57Counts.lean).''',
     '''There are [1,546 accepted tuples](../lean-unaudited/scratch/connes/Clip57Counts.lean); the audit evaluated the same count directly from the game.''')
sub1('''Thus Clip57 gets the sorted answer counts down to their minimum.''',
     '''As recalled in §5.6, that implication is not new. Thus no perfect commuting separation has two answers for both players, and Clip57 has three and two.''')

# ---------------------------------------------------------------- A.1 wording
sub1('''The following index uses the prefix `MIPStar.Connes.` unless a name starts with `MIPStar.`.''',
     '''The following index uses the prefix `MIPStar.Connes.` unless a name starts with `MIPStar.`. Links into `lean/` point at modules of the independently audited closure; links into `lean-unaudited/` point at modules that only the authoring agent has compiled. Membership of a module in the audited closure means that it was rebuilt, not that every declaration in it was read.''')

# ---------------------------------------------------------------- A.3 additions
sub1('''* **Mermin and Peres.**''', '''* **Ji, Natarajan, Vidick, Wright and Yuen.** \\(\\mathrm{MIP}^*=\\mathrm{RE}\\), arXiv:2001.04383. The first proof that \\(C_{\\rm qa}\\ne C_{\\rm qc}\\), and hence of negative answers to Tsirelson's problem and to Connes' embedding problem. Nothing in the present argument uses that proof.
* **Coladangelo and Stark.** *Unconditional separation of finite and infinite-dimensional quantum correlations*, arXiv:1804.05116. An explicit correlation in \\(C_{\\rm qs}\\setminus C_{\\rm q}\\). The device of a "cartoon proof" preceding the estimates in §1 follows the exposition of that paper.
* **Cleve, Høyer, Toner and Watrous.** *Consequences and limits of nonlocal strategies* (2004). Binary games with a perfect finite-dimensional quantum strategy have a perfect classical one; see §5.6 and §6.3.
* **Mermin and Peres.**''')
sub1('''* **Alekseev–Liu–Thom (ALT), arXiv 2609.37761.**''', '''* **Alekseev–Liu–Thom (ALT), *Spectral gap, internality of relative commutants, and non-hyperlinear groups*, arXiv 2609.37761.**''')
sub1('''* **Gao–Yu–Zhi, arXiv 2610.10248.**''', '''* **Gao–Yu–Zhi, *An explicit counterexample to Tsirelson's problem via a linear system game*, arXiv 2610.10248.**''')
sub1('''* **Wang–Zhi, arXiv 2610.01536.**''', '''* **Wang–Zhi, *Explicit polynomial counterexamples to Connes' embedding conjecture*, arXiv 2610.01536.**''')
sub1('''* **Gao–Yu–Zhi, arXiv 2612.09484.**''', '''* **Gao–Yu–Zhi, *Separating quantum models in the synchronous Tsirelson problem*, arXiv 2612.09484.**''')
sub1('''Line numbers refer to the local source copies.''', '''Line numbers refer to the arXiv source files of the cited versions, which are not redistributed with this paper.''')

t = t.rstrip('\n') + '''

### A.4. Disclosure of AI use

This paper and the formal development behind it were produced by AI systems. The division of labour was as follows.

* **Proofs, Lean code and first draft.** An OpenAI Codex agent (model GPT-6.3, referred to in the project notes as "Astra") found the construction, wrote all Lean proofs, ran the searches that produced the tables, and wrote the first draft of this text, including the discovery narrative. The "we" of the exposition is an expository convention.
* **Orchestration and review.** Anthropic's Claude directed the work, performed the independent audit of the companion theorem described in A.2, reviewed this draft against the notes and the Lean sources, and made the corrections listed in the repository's `REVIEW.md`. Claude also wrote the LaTeX version.
* **Human role.** AUTHOR_NAME commissioned and supervised the project and will take responsibility for the content of the paper on submission. As of this draft no human has verified the mathematics or the text line by line. [AUTHOR_NAME: state here what you have personally verified.]

No AI system is listed as an author. Where a Lean proof exists, a claim rests on Lean's kernel and on the match between the formal statement and the prose, not on the prose argument. A.2 states which claims those are and who has checked each. So far the checkers have all been AI systems.
'''

t += r'''
## References

* V. Alekseev, J. Liu and A. Thom, *Spectral gap, internality of relative commutants, and non-hyperlinear groups*, arXiv:2609.37761 (2026).
* R. Cleve, P. Høyer, B. Toner and J. Watrous, *Consequences and limits of nonlocal strategies*, Proc. 19th IEEE Conference on Computational Complexity (2004), 236–249.
* A. Coladangelo and J. Stark, *Unconditional separation of finite and infinite-dimensional quantum correlations*, arXiv:1804.05116 (2018).
* M. Gao, T. Yu and L. Zhi, *An explicit counterexample to Tsirelson's problem via a linear system game*, arXiv:2610.10248 (2026).
* M. Gao, T. Yu and L. Zhi, *Separating quantum models in the synchronous Tsirelson problem*, arXiv:2612.09484 (2026).
* Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP\* = RE*, arXiv:2001.04383 (2020).
* N. D. Mermin, *Simple unified form for the major no-hidden-variables theorems*, Phys. Rev. Lett. **65** (1990), 3373–3376.
* A. Peres, *Incompatible results of quantum measurements*, Phys. Lett. A **151** (1990), 107–108.
* W. Slofstra, *The set of quantum correlations is not closed*, Forum Math. Pi **7** (2019), e1.
* W. Slofstra, *Tsirelson's problem and an embedding theorem for groups arising from non-local games*, J. Amer. Math. Soc. **33** (2020), 1–56.
* W. Slofstra and T. Vidick, *Entanglement in non-local games and the hyperlinear profile of groups*, Ann. Henri Poincaré **19** (2018), 2979–3005.
* J. Wang and L. Zhi, *Explicit polynomial counterexamples to Connes' embedding conjecture*, arXiv:2610.01536 (2026).
'''
open(out, 'w').write(t + '\n')

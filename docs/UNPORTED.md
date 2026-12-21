# Claims that are NOT in this repository

**Everything on this page is a claim from a separate development tree or from unreviewed paper notes. None of it is proved in this repository. None of it has been independently verified unless the entry says so. Do not cite anything here as a result of this repository.**

The list exists so that statements made in earlier versions of the README and the paper have one clearly marked home, and so that a reader who meets one of these numbers elsewhere can see its status. "Development tree" means a separate Lean project, not published here, from which this repository was extracted; a theorem "in the development tree" was built there by the session that wrote it, with the standard three axioms reported, and has not been ported here. A port of the sharper game bounds was attempted and abandoned because about 270 shared modules have diverged.

What *is* proved here is listed in the [README](../README.md).

## 1. Sharper gaps for the 3 × 3 game D

| Claim | Source | Status |
|---|---|---|
| Finite-dimensional value of D at most 1 − 2^−294 | development tree, `Phase3Gap.July.paper` | Lean in the development tree only. Not here. This repository proves 2^−302 (`Phase3Gap.Fjord.paper`). |
| Finite-dimensional value of D at most 1 − 2^−288 | development tree, `AgyGap.AgyDouble.paper` | Lean in the development tree only. Not here. |
| Sharper exponents for the seven further tables (for example 334, 301, 282, 301, 282, 279, 343) and about 200 further game statements | development tree, `Phase3Gap.July`, `AgyGap.Wave1` | Lean in the development tree only. Not here. |

## 2. Other small games

| Claim | Source | Status |
|---|---|---|
| A game with 97 × 59 questions and 3 × 2 answers, commuting value 1, finite-dimensional value at most 1 − 2^−370 | development tree, `Jasper.jasper` | Lean in the development tree only. Not here. The 3 × 2-answer game in this repository is game C (150 × 86 questions, exponent 1235). |
| A game with 51 × 31 questions and 4 × 4 answers, commuting value 1, finite-dimensional value at most 1 − 2^−270 | development tree, `July.plainBraid` | Lean in the development tree only. Not here. |
| Two-answer games (92 × 92 and 126 × 60 questions) whose commuting value exceeds their finite-dimensional value by a multiple of 2^−330 | development tree, `Wave1.spinelBalanced`, `Wave1.spinelThin` | Lean in the development tree only. **These are not games of commuting value 1** (the commuting values are 4997/5256 and 4037/4200). They separate the two values; they are not perfect separations and are never to be listed with games D and C. |

## 3. Lower bounds

All for games with commuting value 1; "gap one half" means finite-dimensional value at most 1/2.

| Claim | Source | Status |
|---|---|---|
| `three_two_five_six`: finite-dimensional value < 1 and answers at most 3 × 2 force questions at least 5 × 6 | development tree | Lean in the development tree only, built by its authoring session only. This repository proves 4 × 6 (`LowerBd.three_two_six`). |
| `binary_opposite_four` | development tree | Reported by name only; the exact statement was not available when this page was written. Not here. |
| At gap one half: nX · nY · nA · nB ≥ 3,888 | development tree | Latest reported figure (earlier reported: 1,540, then 1,680; under a product question distribution 2,916). Not here; not independently rebuilt. |
| At gap one half: nA + nB ≥ 17 | development tree | Latest reported figure (earlier reported: 12). Not here. |
| At gap one half: at least 13 bits in total with each message rounded to whole bits | development tree | Latest reported figure (earlier reported: 12). Not here. |
| At gap one half, per side (as last recorded, `half_large`; later figures may be stronger): at least 5 questions and 3 answers; at most 5 questions ⇒ at least 9 answers; at most 6 ⇒ at least 7; at most 7 ⇒ at least 6; at most 4 answers ⇒ at least 10 questions; at most 3 answers ⇒ at least 16 questions | development tree | Not here; not independently rebuilt. |
| At gap one half: at least 3 question bits per player | amplification notes | Paper argument. Not here. |

## 4. Attainment of the commuting value

| Claim | Source | Status |
|---|---|---|
| `perfect_realization`: the commuting value 1 is attained by a commuting-operator strategy | development tree | Reported by name only. Not here. The theorems of this repository state `coValue = 1`, a supremum; see [TRUST.md](TRUST.md), section (a), point 5. |

## 5. Total communication below 832 kB, and answer lengths

The 832 kB bound (`GapFormal.scale_price_bytes`) is a Lean theorem of this repository. Every smaller figure is a paper argument written by an AI system, checked only by other AI systems, with parameters found by numerical search, and with Lean checks of small arithmetic identities and conditional steps only. The figures were still changing when this page was written.

| Claim | Source | Status |
|---|---|---|
| Commuting value 1 and finite-dimensional value ≤ 1/2 with 3,034,592 bits (about 379 kB) of total communication, variable message lengths under a joint cap; 3,083,808 bits at fixed widths | development ledger (latest figure) | Paper only. Not reviewed. |
| Earlier figures: 3,253,008; 11,372,808; 13,467,400; 14,533,858; 463,089,040 bits | development ledger; `communication.pdf` in [notes/amplification](../notes/amplification/README.md) for 13,467,400 and 14,533,858 | Paper only. Not reviewed. |
| The game of `questions31` (31 question bits per player, finite-dimensional value ≤ 0.495) can be taken with answers shorter than 2^10393 bits | `subspace.pdf` in [notes/amplification](../notes/amplification/README.md) | Paper only. The Lean theorem `questions31` states no bound on the answers. |
| A variant with finite-dimensional value ≤ 0.4999 and answers shorter than 2^993 bits; a 121-bit-question variant with answers shorter than 2^625 bits | [notes/amplification](../notes/amplification/README.md) | Paper only. Not reviewed. |

## 6. Remarks in the paper that are not machine-checked

* The limiting (qualitative) proof of the key lemma, the cartoon of §1 and the single-cut argument of §5.4 of the [paper](../paper/PAPER.md) are prose.
* The reduction from three answers per player to three against two (Remark in the paper's related-work section) is a sketch: not machine-checked, not independently reviewed, and it gives finite-dimensional value < 1 with no quantified gap.
* That a constant-question-length separation follows from Natarajan–Zhang's hypercompression theorem applied to the game of MIP\* = RE §12.3 is our inference; neither paper states it.

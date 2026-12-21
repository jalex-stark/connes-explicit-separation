# Claims that are NOT in this repository

**Everything on this page is a claim from a separate development tree or from unreviewed paper notes. None of it is proved in this repository. None of it has been independently verified unless the entry says so. Do not cite anything here as a result of this repository.**

The list exists so that a reader who meets one of these numbers elsewhere (for instance in an earlier version of this repository) can see its status. "Development tree" means a separate Lean project, not published here, from which this repository was extracted. A theorem "in the development tree" was built there, with the standard three axioms reported, and has not been ported here or rebuilt independently. Names such as `July`, `AgyGap`, `Wave1` and `Jasper` are module names in that tree and carry no meaning. No claim is made for anything on this page.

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
| Two-answer games (92 × 92 and 126 × 60 questions) whose commuting value exceeds their finite-dimensional value by a multiple of 2^−330 | development tree, `Wave1.spinelBalanced`, `Wave1.spinelThin` | Lean in the development tree only. **These are not games of commuting value 1** (the commuting values are 4997/5256 and 4037/4200); they separate the two values only. |

## 3. Lower bounds

The statements below are worded from the Lean sources in the development tree. Each was built only by its authoring session and has not been independently rebuilt. (By contrast, the seven lower bounds that are in this repository were rebuilt independently.) Throughout, `C` is any game, nX, nY are its numbers of questions and nA, nB its numbers of answers.

For games with commuting value 1 and finite-dimensional value < 1:

| Theorem (development tree) | Statement |
|---|---|
| `three_two_five_six` | nA ≤ 3 and nB ≤ 2 imply nX ≥ 5 and nY ≥ 6. (This repository proves nX ≥ 4 and nY ≥ 6, `LowerBd.three_two_six`.) |
| `binary_opposite_four` | nB ≤ 2 implies nX ≥ 4, and nA ≤ 2 implies nY ≥ 4: a player with two answers forces at least four questions for the *other* player. |
| `binary_volume` | nA ≤ 2 or nB ≤ 2 implies nX · nY · nA · nB ≥ 180. |

For games with commuting value 1 and finite-dimensional value ≤ 1/2:

| Theorem (development tree) | Statement |
|---|---|
| `half_large` | On each side, with m questions and k answers: m ≥ 5; k ≥ 3; m ≤ 5 implies k ≥ 9; m ≤ 6 implies k ≥ 7; m ≤ 7 implies k ≥ 6; k ≤ 4 implies m ≥ 10; k ≤ 3 implies m ≥ 16. |
| `half_seven_grid` | nX = 7 and nY = 7 imply nA ≥ 9 and nB ≥ 9. |
| `half_seventeen` | nA + nB ≥ 17. |
| `half_3888` | nX · nY · nA · nB ≥ 3,888. |
| `half_thirteen_bits` | ⌈log₂ nX⌉ + ⌈log₂ nY⌉ + ⌈log₂ nA⌉ + ⌈log₂ nB⌉ ≥ 13. |

## 4. Attainment of the commuting value

| Theorem (development tree) | Statement |
|---|---|
| `perfect_realization` | For a game G with finite question and answer sets, `coValue = 1` implies that some commuting-operator strategy on a Hilbert space wins with probability exactly 1. Built only by its authoring session; not independently rebuilt. Not in this repository, whose theorems state `coValue = 1` as a supremum; see [TRUST.md](TRUST.md), section (a), point 5. |

## 5. Total communication below 832 kB, and answer lengths

The 832 kB bound (`GapFormal.scale_price_bytes`) is a Lean theorem of this repository; its development-tree version and that of `questions31` were also rebuilt independently. Every smaller figure is an unreviewed paper argument, with parameters found by numerical search and with Lean checks of small arithmetic identities and conditional steps only.

| Claim | Source | Status |
|---|---|---|
| Commuting value 1 and finite-dimensional value ≤ 1/2 with 3,034,592 bits (about 379 kB) of total communication | development notes | Paper only. Not reviewed. |
| Bounds of 13,467,400 bits and larger | `communication.pdf` in [notes/amplification](../notes/amplification/README.md) | Paper only. Not reviewed. Superseded by the Lean theorem above. |
| The game of `questions31` (31 question bits per player, finite-dimensional value ≤ 0.495) can be taken with answers shorter than 2^10393 bits | `subspace.pdf` in [notes/amplification](../notes/amplification/README.md) | Paper only. The Lean theorem `questions31` states no bound on the answers. |
| A variant with finite-dimensional value ≤ 0.4999 and answers shorter than 2^993 bits; a 121-bit-question variant with answers shorter than 2^625 bits | [notes/amplification](../notes/amplification/README.md) | Paper only. Not reviewed. |

## 6. Remarks in the paper that are not machine-checked

* The limiting (qualitative) proof of the key lemma, the cartoon of §1 and the single-cut argument of §5.4 of the [paper](../paper/PAPER.md) are prose.
* The reduction from three answers per player to three against two (Remark in the paper's related-work section) is a sketch: not machine-checked, not independently reviewed, and it gives finite-dimensional value < 1 with no quantified gap.
* That a constant-question-length separation follows from Natarajan–Zhang's hypercompression theorem applied to the game of MIP\* = RE §12.3 is our inference; neither paper states it.

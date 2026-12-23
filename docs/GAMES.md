# Two finite referees

This page describes the referees of the two named constant-gap games, both in
`MIPStar.GapFormal`. A last section says how the unnamed game of `half_gap_bytes` differs. A `CGame` numbers each alphabet from zero, stores a
nonnegative integer weight per question pair and gives a Boolean predicate on the two questions
and two answers. Normalize the weights by their sum to sample a pair. The descriptions below
use the structured labels before numbering. Some choices fix the table once and for all.
The players and the referee use the same choices on every play.

## `questions31Game`

**Questions and law.** Alice and Bob receive independent uniform 31-bit strings. Every pair
has weight one. There are four nested inspections. The table gives the question length at
each level and the number of bits in the two local affine outputs.

| Level | Question | Alice | Bob | Contents of one answer entry |
|---|---:|---:|---:|---|
| Ticket inspection | 588 | 7 | 7 | A two-bit Ticket answer |
| First closed square | 66 | 14 | 2 | Two 1,176-bit strings and one previous answer |
| Second closed square | 59 | 10 | 2 | Two 132-bit strings and one previous answer |
| Final square | 31 | 9 | 2 | Two 59-bit strings and two previous answers |

**Answers.** For a row with widths \(b,r,s\), list every binary affine map from \(b\) bits
to \(r\) bits on Alice's side and to \(s\) bits on Bob's. A map is an arbitrary matrix and an
offset. Each player answers with a table indexed by every pair of maps, local map first.
There are \(2^{(b+1)(r+s)}\) entries, even when several map pairs produce the same questions.
One old answer fits either role in a closed square because both old alphabets have equal size.
Thus the exact successive lengths in bits are

\[
  L_1=2\cdot2^{8246},\quad L_2=(2352+L_1)2^{1072},\quad
  L_3=(264+L_2)2^{720},\quad L_4=(118+2L_3)2^{352}.
\]

Each final alphabet has \(2^{L_4}\) members. Lean proves \(2^{10392}<L_4<2^{10393}\).
The length is singly exponential in the combined seed lengths. The alphabet size is
doubly exponential. This count concerns the full tables, with no compression claim.

**Referee.** Starting at the last row, evaluate both maps on the two questions, decode the
resulting words and check the two corresponding entries. Require success for **every** map
pair. At the bottom, the words select one of 121 and one of 101 Ticket questions and the
entries must pass Ticket. Higher up, prefixes select a row and column of a square. Compare
the binary parity functions of the two strings on every mask. The column selects Alice's
first, second or XOR parity. The row selects Bob's first, second or a pair of transformed
masks, with a dot-product correction in the third column. The fourth role skips parity.

In a closed square, cells 11 and 22 check copies of a string and an old answer. Cells 41
and 24 check the corresponding half-string and old answer. Cell 44 requires matching
old questions and matching old comparison outputs. In the final square, cells 11, 12,
21 and 22 run the previous verifier. Column 1 picks Alice's second string and first old
answer, column 2 her first string and second old answer. Bob uses the same rule by row.
The exact readouts are `leftView`, `rightView`, `hybridTrial` and `dataTrial`.

**Execution.** Fix Ticket encodings, prefix assignments, masks and their linear maps,
comparison summaries, old-answer decoders and enumeration orders. The masks have an
existence proof by counting. One could search finite lists with a rank and distance test
and use fixed bases. Evaluation and recursion would then be finite algorithms. Even
writing one full answer is far beyond practical computation.

---

## `scalePriceGame`

**Questions and answers.** A question is a list of 4,048 prompts or a single overflow
symbol. Each player returns a fixed 1,268,503-bit string. The table gives the nominal
widths used for each list entry. A local address comes from either a 100-bit or a 98-bit
space. Use the corresponding width in each of the first two rows.

| Prompt | Question bits | Reply bits | Reply contents |
|---|---:|---:|---|
| Address and line | 426 or 424 | 270 | 15 field coefficients |
| Address and keyed batch | 789 or 787 | 84 | Twelve seven-bit tags |
| Full continuation | 633 | 504 | 19 field claims and 18 nine-bit tags |
| Prefix at stage \(j=0,\ldots,17\) | \(293+18j\) | 1,026 | 57 field coefficients |

Use the field of size \(2^{18}\) for arithmetic. The address construction uses the field
of size \(2^{10}\). Draw both addresses independently and uniformly, a fair bit selecting
the local one and a uniform 86-bit index of a linear weight on the comparison rows.
These form the header for full and prefix prompts. A full prompt adds a uniform point
in 18 dimensions and a uniform 21-bit hash index. A prefix keeps only the first \(j\)
coordinates after the header. A line through a point uses a uniform slope in fixed
linear coordinates, with direction \((1,t,\ldots,t^{17})\). A batch uses independent
uniform origin and direction, twelve fixed distinct parameters and a 38-bit key drawn
from a chosen rational law.

**Pair law.** Draw trials independently. In each trial choose a row below with the
indicated mass divided by 100,000,000. Randomly interchange the two sides with probability
one half. The role of the row is hidden.

| Mass | Pair of prompts |
|---:|---|
| 55,823,739 | Two independent lines through one uniform point at one address |
| 24,858,731 | A batch and a line through a uniform slot at that address |
| 2,838,088 | Independent batches at one address |
| 2,173,013 | Full continuation and a line through its point at its selected address |
| 10,630,397 | Full continuation and its prefix at a uniform stage |
| 1,134,719 | Two independent continuations with the same addresses and weight, opposite selections |
| 2,541,313 | Two independent prompts from the mixture below |

For the independent draws, the relative weights of line, batch and full are
\(2039178u,2039178(1-u),502135\), where
\(u=2584773906048768722/3219138731732081163\). Each uses its own marginal law.
If a list exceeds 2,060,302 question bits, replace it with the overflow symbol.
Add the probabilities of all preimages of each visible pair. The integer weights
realize these probabilities up to common scaling.

**Referee.** Accept on either question overflow or if either required reply length
exceeds its cap. Otherwise unpack both answers and check every compatible comparison
in both orders in every trial, regardless of which row was drawn. Compare line values
at common points and compressed line values against batch tags. At a full prompt's
point, interpolate the selected weighted cubic comparison rows using the line value
and compare with the last claim. For a prefix, check the report polynomial's sum on
the 15 grid nodes, its value at the next coordinate and its hash against the two
adjacent claims and tag. Oppositely oriented full prompts with matching addresses
and weight must agree on their first claim. When no comparison applies the test passes.

**Execution.** Fix field representations and bases, incidence and hash families,
address-dependent record layouts, cubic coefficients, grid and key sampler. Implement
the finite edge tests, concrete packing and decoding (including unused labels), and
integer sampling of the rational law. The current proof chooses several large lists by
existence, so it supplies neither their entries nor executable code for the named table.
No measurement or optimization is part of the referee.

---

## The game of `half_gap_bytes`

`GapFormal.HalfGap.half_gap_bytes` states that a game with four messages of at most 566,382
bytes exists. Its witness is built inside the proof and has no name in Lean, so it is not
described here. Its trial is of the same kind as that of `scalePriceGame`, with points in 17
dimensions, and it makes the same kinds of classical choices. The 2,843 trials are combined
differently. There is no overflow symbol: a question list is admissible when its length and the
length of the replies it requires fit fixed budgets, and the question pair is drawn from the
repeated game conditioned on both lists being admissible.

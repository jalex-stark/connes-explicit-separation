# Two nested squares on nine question pairs

This is our 61 × 58 answer example. Its [Lean theorem](DoubleGames.lean)
is `MIPStar.Connes.Double.First.closed`. It proves validity,
the question and answer counts, nine weight entries,
commuting value one, finite value at most \(1-2^{-590}\)
and the minimality of the question counts for a perfect
commuting separation. The theorem is uniform in finite dimension.
There is no claim of minimal alphabet size.

[The explicit table](double_table.txt) uses zero-based indices.
G gives the title and four dimensions. W gives a question pair
and its integer weight. V gives a winning quadruple \(x,y,a,b\).
All other quadruples lose. The table has nine weights, all one,
and 6,735 winning entries. A separate reconstruction in
[double_check.py](double_check.py) agrees on all 31,842 entries.
The file SHA-256 is
`0984df7b0dbae398576e4ea7f5f4bfaaf98c06100f53bd5ba2d37ecf33178e47`.

## §1. Measurements selected by local answers

Questions are \(x,y\in\{0,1,2\}\). Each side returns two square
answers followed by a payload letter, with a singleton filler
at inactive payload positions. A square answer is a pair of
bits represented by \(0\le a<4\), most significant bit first.
Write \(s(a)\) for the triple of those bits followed by their
exclusive or. For Bob put \(t_j(b)_i=s(b)_i\oplus[i=j=2]\).
The square accepts exactly when \(s(a)_y=t_y(b)_x\).

A site \(u=(x,a)\) records the question and first answer. Write
\(u\sim v\) if the first square accepts these two sites. The
sites choose the second questions \(r(u)\) and \(c(v)\).
A slot \((u,i)\) also records the local outcome of the second
square. Two slots can be used together exactly when both square
conditions hold. The resulting verifier then checks the payload.
All these choices are deterministic and local. See
[DoubleRules](DoubleRules.lean).

Use the finite rectangular state model with \(\|T\|_2=1\)
and projective measurements, afforded by the dilation in
[DuoNaimark](DuoNaimark.lean). The right action includes the
transpose. If total loss is at most \(2^{-2L-4}\), any Cartesian
product of local events at one pair which entails rejection
has amplitude at most \(\delta=2^{-L}\), since the pair has
probability \(1/9\). This holds for whole sets of answers,
without paying their cardinality. [DoubleLoss](DoubleLoss.lean)
makes this observation after reading the compressed reports.

Use the transport of [WideRoute](WideRoute.lean) and the
origin bound of [WideOrigin](WideOrigin.lean). For a square
with test tolerance \(\epsilon\) and \(256\epsilon\le1\), the
common unnormalized origin \(S\) has norm at least \(3/8\).
At each compatible pair there are local unitaries sending
\(S\) within \(345\epsilon\) of a scalar of modulus at most 2
times the joint square block. Each unitary is indexed by the
corresponding local site. The scalar may depend on both sites.
Contract by the desired event projections and normalize the
origin. A bound \(z\) on the projected joint block gives at most
\[
 (8/3)(345\epsilon+2z)\le920\epsilon+6z.
\]
[DoubleRoute](DoubleRoute.lean) proves this reusable inequality.
For the outer square take \(\epsilon=32\delta\) and \(z=\delta\).
[DoubleOuter](DoubleOuter.lean) gives a single new normalized
state and one four-by-four report measurement per site, with
rejection bound \(\eta=29446\delta\) on all outer edges.

## §2. Recovering the inner square from partial comparisons

For each row color fix a left representative, and similarly
for each column color on the right. For every site and every
opposite representative there is a length-three path staying
within that row and column color pair. Repeated edges are
permitted. This is the only connectivity certificate needed.

On one edge, the two off-diagonal blocks for a given bit
have norm at most \(\eta\) each. Hence its two projections
\(P,Q\) satisfy \(\|PT-TQ\|_2\le2\eta\) on the new state,
which we again call \(T\). By the triangle inequality along
the three-edge paths the bound becomes \(6\eta\).
[DoublePaths](DoublePaths.lean) proves both assertions.
In particular, at any pair of representatives a forbidden
inner outcome pair is a contraction of this difference for
a mismatching bit. Thus the representatives form a square
at tolerance \(32\cdot6\eta=192\eta\).

The first two bits determine the entire four-way outcome.
For fixed bits every left copy of a row is within \(12\eta\)
on the state of a common ordered product of two remote
projections. Indeed \(ABT\) is close to \(ATD\), then to
\(TCD\), using the separate comparisons with \(C,D\).
This uses no commutation of \(C,D\). The right argument uses
the two row positions 0 and 1, at which the column parity
correction vanishes. Hence copies of one color can be
interchanged on the state at cost \(24\eta\) per side.
The joint block differs from the representative block by
at most \(48\eta\). See [DoubleCorners](DoubleCorners.lean)
and [DoubleCenter](DoubleCenter.lean).

## §3. Payload loss and repeated rows

At a pair of reachable slots intersect both payload events
with the corresponding actual inner outcomes. This joint
amplitude is at most \(\eta\) for any two events forcing a
payload rejection. Replace the inner square block by the
representative block, leaving the payload projections outside.
The bound becomes \(49\eta\). Apply §1 again at the representative
square with the same unitaries for every occurrence of a color.
[DoubleInner](DoubleInner.lean) obtains one measurement per slot
on a common normalized state, with amplitude bound
\[
       \rho=(920\cdot192+6\cdot49)\eta=176934\eta.
\]

[The old board](Weft/Equal.lean) has 41 questions per side.
Its first row has degree 31, but a slot reaches only 12 slots
on the other side. We use five slots for the first row, all
of them adjacent to a single right-hand mirror. This mirror
requires equality of the payload outcomes. For one outcome
and one copy the two off-diagonal blocks imply a projection
comparison at cost \(2\rho\). Two copies therefore differ
by at most \(4\rho\) on the state. In each old test use the
available copy and then restore the designated one. This
proves the old loss condition with amplitude \(5\rho\) and
old trial parameter \(32\cdot5\rho\). See
[DoublePlacement](DoublePlacement.lean) and [DoubleRestore](DoubleRestore.lean).

The arithmetic is
\[
 160\cdot176934\cdot29446=833599770240\le2^{40}.
\]
Take \(L=r+47+40\). Both applications of the origin estimate
then satisfy their smallness hypotheses. The trial meets the
\(2^{-r-47}\) requirement of Weft.Equal.forces, yielding
a rectangular witness at \(2^{-r}\), excluded for \(r=206\).
[DoubleSound](DoubleSound.lean) gives the loss exponent
\(2L+4=2r+178=590\).

## §4. Placement checks

We identified a balanced coloring with the required paths in
[double_colors.py](double_colors.py), searched common mirror
positions with [double_seat.py](double_seat.py) and used a
backtracking search [double_fit.py](double_fit.py) to place the
nonrepeated rows and ordinary columns. These were jobs 1217-64ef,
1217-72d1 and 1217-8ea1. The [JSON assignment](double_braid41e_15_14_5.json)
is a search result. [double_emit.py](double_emit.py) recomputes
the paths and emits [DoubleData](DoubleData.lean).
[DoubleFirst](DoubleFirst.lean) checks all paths and all
coverage conditions directly in Lean. It uses the supported
pairs of the Lean board. Its proof is independent of the TSV,
the search programs and the JSON interpretation.

Use site number \(4x+a\) and slot number \(4(4x+a)+i\).
The row colors in site order are \(000022122111\) and the
column colors \(212001102012\). The representative site numbers
are \(0,6,4\) and \(3,1,2\), respectively. The five occurrences
of old row 0 are slots \(11,14,27,29,38\). The mirror is
slot 15. The other forty rows and forty-one columns each
have one slot. These placements cover all 164 old pairs.

## §5. Accounting for the alphabets

Each question has sixteen possible two-square transcripts.
With \(d\) active slots it uses \(4d+(16-d)=16+3d\) letters.
Each of the three left questions has exactly 15 active slots
and each of the three right questions exactly 14. The common
alphabets therefore have sizes 61 and 58. In increasing slot
order take intervals of length four at active slots and length
one elsewhere. [DoubleEncode](DoubleEncode.lean) and
[DoubleTable](DoubleTable.lean) prove this packing preserves
the verifier and its uniform weights.

## §6. Commuting value

[The exact old strategy](Weft/Exact.lean) is a restriction of
the two-sided regular representation of the signed group model.
[DoubleCopies](DoubleCopies.lean) appends a right-hand measurement
of each left row. The off-diagonal amplitudes on identical
questions vanish, so it wins every mirror check. Play the first
square on an independent tensor factor, and, on a second factor,
play the second square with the locally named questions. On a
third factor measure the selected old question or mirror.
A failing square test has zero probability. If both pass, a
failing payload condition has zero conditional probability.
[DoublePerfect](DoublePerfect.lean) uses the adaptive
tensor construction twice. Grouping the unused letters as
in §5 gives the claimed commuting strategy. See
[DoubleComplete](DoubleComplete.lean).

## §7. Verification

[DoubleGames](DoubleGames.lean) combines the proofs with
[HingeFlux](HingeFlux.lean). All twenty Double modules in this
guide, including [DoubleExport](DoubleExport.lean), passed
in 1217-251a. See [batch](p2logs/c38.txt),
[closed result](p2logs/DoubleGames.log) and
[raw export](p2logs/DoubleExport.log). The only reported axioms
for the closed result are propext, Classical.choice and
Quot.sound. The independent table comparison is supplementary.
Run `python3 -B double_check.py` here after the Lean export.

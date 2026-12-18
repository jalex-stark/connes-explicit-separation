# Recovering omitted ternary questions

The smaller games keep the binary pins of [WIRE](WIRE.md) and omit many of
the ternary questions. Both [finite soundness](ClipSound.lean) and
[commuting perfection](ClipPerfect.lean) are uniform theorems.
The estimates apply on a general rectangular state \(T\). In particular
no assumption is made on the smallest nonzero Schmidt coefficient.

## 1. Format

A pin is an ordered pair (binary question, specified outcome). Its complement
specifies the other outcome on the same question. Each ternary question
specifies one primary pin \(A\) and a list of secondary pins \(B\).
The primary event must occur exactly when Alice answers \(0\) or \(1\).
On each secondary comparison a non-null answer must be \(0\) if the
specified event occurs, and \(1\) otherwise. The null answer passes all
secondary comparisons. [ClipQuery](ClipQuery.lean).

For a two-matching gate, one such ternary question checks a second sign
only on one branch of the first. If both signs have approximate projection
mirrors, this gives a measurement for the other branch too. Indeed either
sign can serve as primary in the reconstruction. For physical boxes with
just one relevant conditional comparison the same observation applies.
The assignment in [clip.py](clip.py) matches as many as possible of the
signs still requiring mirrors to distinct two-matching gates. In Clip57
there are 27 such gates, of which only two need both branches. Removing
unused side tests and reusing single comparisons also reduces the 84 side
questions to 61. The other 30 gates use two questions each. This gives
\(60+29+61=150\).

## 2. Linear error estimates

Assume a projection model with forbidden amplitudes at most \(\delta\)
in Frobenius norm. As in WIRE this costs no extra hypothesis on finite
strategies. Say \(U\simeq_j V\) for \(\|U-V\|_F\le j\delta\).
Right projections already incorporate transposition. For a ternary
question write \(F_0,F_1\) for its non-null projections and \(H=F_0+F_1\).
Then
\[
 HT\simeq_3 TA,\qquad F_0T(I-B)\simeq_1 0,\qquad F_1TB\simeq_1 0 .
\]
Thus \(F_0T\simeq_5 TAB\), with the analogous estimate for \(F_1\).
If two questions use complementary primary pins and both compare a
particular binary event, summing the relevant slots gives a Hermitian
\(L\) with \(LT\simeq_{10}TB\). No commutation of slots from distinct
questions was used. Put \(P=1_{[1/2,\infty)}(L)\). By spectral calculus
\(P\le4L^2\) and \(I-P\le4(I-L)^2\), even for eigenvalues outside
\([0,1]\). Apply the first to \(T(I-B)\), the second to \(TB\),
and add norms. This gives \(PT\simeq_{40}TB\).
[ClipHalf](ClipHalf.lean), [ClipMeet](ClipMeet.lean) and [ClipRead](ClipRead.lean).

The missing branch requires a **reverse** estimate. Let \(D=(T^*T)^{1/2}\).
For a projection mirror \(PT\simeq_j TB\), apply the
[absolute-value inequality](Cut/Common.lean) to the two reflections
\(I-2P,I-2B\) and the adjoint state. Then \(DB\simeq_{2j}BD\).
Also \(\|DZ\|_F=\|TZ\|_F\) for every right matrix \(Z\).
We have \(TAB(I-A)\simeq_8 0\) by the 5-unit slot estimate and
\(F_0 H=F_0\). Reversing the product by taking the adjoint and moving
\(D\) through the three factors gives
\[
 T(I-A)BA\simeq_{8+4\cdot3+2\cdot40}0,\qquad TAB\simeq_{108} TBA .
\]
The commutator estimate survives swapping the signs and taking either
complement. [ClipTurn](ClipTurn.lean), [ClipMeet.near_of_meet](ClipMeet.lean).

Now let \(A,B\) be the desired oriented events in either order and
\(P,Q\) their mirrors, each with error \(40\delta\). For \(L=PQP\),
\[
 LT\simeq_{120}TABA\simeq_{108}TAB .
\]
The second step bounds \(TAB(I-A)\) by using the commutator.
The half cut \(G\) of \(L\) satisfies \(G\le P\).
Use the measurement \(G,P-G,I-P\) on the left. The norm of
\(GT(I-B)\) is at most \(2\cdot228\delta\).
Since \(LP=L\), the norm of \((P-G)TB=(I-G)PTB\) is at most
\(2(40+228)\delta\), using the complementary spectral inequality.
The uniform conditional error budget \(640\delta\) and primary budget
\(3\cdot640\delta\) therefore suffice. [ClipSplit](ClipSplit.lean),
[ClipSynthesize](ClipSynthesize.lean). This route avoids applying
Cauchy–Schwarz to a small probability difference and then taking another
square root.

## 3. The reconstruction certificate

A `Probe` supplies each binary sign from one primary question or a pair
of complementary questions. A `Recipe` supplies each larger ternary
question by one of three instructions.

* Keep one measured question.
* Use only a primary event. Its mirror gives the activation, with an arbitrary
  choice of the non-null outcome.
* Use any orientation of two signs compared in an actual question,
  applying §2.

[ClipRecipe](ClipRecipe.lean) proves these instructions produce
measurements. [ClipForbidden](ClipForbidden.lean) bounds the amplitudes
for a comparison that the recipe forbids. [ClipBridge](ClipBridge.lean)
checks every failed predicate of the old Wire list is so forbidden,
including when there were several requirements on one old pair.
It follows that the old game has a rectangular model at amplitude cost
\(3\cdot640\delta\). All the instructions are tables of indices with finite
checks. They make no use of the underlying group in this direction.

## 4. The two values

As \(32\cdot25\cdot3\cdot640\le2^{21}\), the norm cost from WIRE
and the preceding recovery give the [lower bound](ClipSound.lean)
\[
 1-\omega_q\ge2^{-2(v+b+34)-j}
\]
when the rectangular exclusion exponent is \(v\), the reading budget
is at most \(2^b\), and the number of comparisons is at most \(2^j\).

In the opposite direction an [origin](ClipOrigin.lean) provides one of
the old four-outcome left measurements, a grouping of its answers into
three classes, and a live occurrence witnessing each binary comparison.
For gates check the sign of every outcome. For shadows check that each
old accepted pair passes the new comparison. [ClipPerfect](ClipPerfect.lean)
then uses the signed representation of WIRE with these groupings.

## 5. Executable data

[emit_clip.py](emit_clip.py) generates the tables. [clip_chunks.py](clip_chunks.py)
breaks the long reductions into small independent lists using
[ClipChunks](ClipChunks.lean). The checks use `decide` with kernel evaluation.
[ClipCount](ClipCount.lean) and [ClipWins](ClipWins.lean) give the exact
lengths from distinctness within each question. There is one primary
comparison with three accepted answer pairs per question. Other comparisons
have four, so the winning list length is four times the number of tests
minus the number of ternary questions.

The readable TSVs use the same one-based coordinates and bit convention as
WIRE. Compare the tables and actual Lean exports with
`python3 -B clip.py cove57 cove58 fold65 fold66 --check`.
[clip_control.py](clip_control.py) evaluates the four-dimensional control
using each origin's recorded answer grouping.

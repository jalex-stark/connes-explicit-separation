# The weighted rectangular estimate

**Proved in Lean.** In [HingeExtract](HingeExtract.lean)
let \(64\le m\le122,\ g\le\lfloor m/2\rfloor\). For a rectangular
witness of vector norm 1 with all intertwining errors and all
word errors on that vector at most \(2^{-m-91}\), the theorem
produces a positive dimension and the six-input conditions
at \(2^{-m}\) and \(2^{-g}\). This improves the 104 extra bits
in [CascadeExtract](CascadeExtract.lean) on the stated interval.
It is a sufficient bound. No optimality is claimed.

We use \(E_U\) for the normalized lazy-walk Dirichlet energy,
\(M_U\) for its Markov operator, \(d_x(X)=\|xXx^{-1}-X\|_2\)
and \(\|\cdot\|_2\) for normalized Hilbert–Schmidt norm. Capital
\(U\) and \(V\) below denote the 95 lamp powers and six shears,
respectively. \(G\) consists of five original lamps, the rotation
and three positive shears. Write \(F\) for one cycle
\[
  Z \xrightarrow{M_V^N} Z_1
    \xrightarrow{\text{rotation average}} X
    \xrightarrow{M_U^N} Y=FZ,\qquad N=2^{18}.
\]
All the maps are linear, unital, positive and contractions in
the Hilbert–Schmidt norm. The positive form of [HEAT §1](HEAT.md)
has seminorm \(L_U(X)=\langle (1-M_U^N)X,X\rangle^{1/2}\).

## §1. Nonuniform errors along a heat path

Here the local errors can vary along the path. The matrices
are positive contractions in operator norm. For \(M=M_U\)
or \(M_V\), \(X_i=M^i X\), suppose
\[
 E_i/200\le D_i+f_i^2,\quad
 E_i=E(X_i),\quad D_i=\|X_i-X_{i+1}\|_2^2,\quad
 \sum_{i<N} f_i^2\le2^{18}q^2 .
\]
The weak gap bound is [score_lamp or score_shear](Accel/Score.lean)
with \(f_i=512\sqrt{\mathrm{score}(X_i)}\). Thus it suffices
to budget \(q^2\) for the sum of scores, including the endpoint.

The strong drop \(E_{i+1}+D_i+D_{i+1}\le E_i\) and the identity
\(\|X_i\|_2^2-\|X_{i+1}\|_2^2=2E_i-D_i\) give, for \(1\le j\le N\),
\[
 \|X\|_2^2-\|X_j\|_2^2+200(E_j+D_j)
       \le202E_0+400\sum_{i<j}f_i^2.
\]
Indeed the first step alone costs at most \(202E_0\), and
the left side increases by at most \(400f_i^2\) in each
subsequent step. Apply this at \(N/2\) to obtain
\(L(X)\le15\sqrt{E_0}+10240q\).
[HingePath](HingePath.lean) checks the telescoping sum.

For \(q=2^{-b}a,\ b\le214,\ \|X\|_2\le2a\),
\((199/200)^{65536}\le2^{-430}\) makes the transient term
at most \(q^2\). [Fees.sums](Accel/SumPath.lean) uses monotonicity
for the remaining \(196608\) steps, giving
\[
  (200+196608)E_N\le200(q^2+2^{18}q^2).
\]
Thus \(\sqrt{E_N}\le17q\), as proved with the seminorm
bound in [HingeRoot](HingeRoot.lean).

## §2. Paying for translated arguments

The original [ledger](Accel/Ledger.lean) sums the score along
the \(V\) and \(U\) paths starting at \(Z\) and the \(U\) path
starting at \(X\), at every block boundary. We also include
the \(U\) paths starting at \(x^{-1}Zx\) for each of the four
remaining entries \(x\) of \(G\). This is enough to apply the
positive form to the translated output of a block, since
that output is the input of the next one. Each path, including
its endpoint, costs at most \(q^2\). We impose this independently
at every boundary \(0,\ldots,k\). [HingeTest](HingeTest.lean)
and [HingeAccount](HingeAccount.lean) prove that a single linear
functional bounds these sums, that time shift discards earlier
constraints, and that recutting \(Q\le4Y\) replaces \(q\) by \(2q\).

Let \(D\) be the initial positive weight. The potential used in
[Accel](Accel/Potential.lean) is
\[
  2\|X-D\|_2^2+\|D\|_2^2-\|X\|_2^2 .
\]
When \(\|X\|_2\le\|D\|_2\), conjugation by \(x\) takes the
potential to at most twice its former value plus \(4d_x(D)^2\).
The proof is the triangle inequality followed by the elementary
two-square bound. Write \(C\) for the original charge per cycle,
\(e\) for a bound on the weighted tests at \(D\), and \(v\)
for the nine displacements there. Each score at a transported
\(D^2\) is bounded by
\[
               11(2e^2+8((2k+1)C+4v^2)).
\]
There are \(7(k+1)(N+1)\) observations. For rectangular error
\(\theta\), the original decoding supplies
\(e=10500000\cdot2\theta,\ v=14\theta,\ C\le(720N+2)(2\theta)^2\).
At \(k=45\) the total charge on \(D^2\) is at most
\(2^{80}\theta^2\). See [HingePot](HingePot.lean),
[HingeFee](HingeFee.lean) and [HingePrice](HingePrice.lean).

## §3. Local displacements at the output

The score controls the rotation, propagation and target tests
at the original starts and endpoints at error \(8q\).
Write \(S(Y)\) for the Euclidean length of the five lamp
displacements. The adjacent-powers inequality in HEAT §2
uses no order condition. Thus
\(18S(Y)^2\le1520E_U(Y)\), so \(S(Y)\le157q\).
The suffix tests imply \(S\) grows by at most \(10e\)
under a rotation in either direction, and an inverse shear
takes it to at most \(9S+5e\), with \(e=8q\). The exceptional
coordinate is a double commutator, bounded using the Euclidean
norm on four distinct coordinates. The tests only need to hold
at the five specified suffixes.

For each of the last four generators,
\(S(x^{-1}Yx)\le9S(Y)+105e\le2253q\).
The longer forward representatives \(0,\ldots,18\) give
\(E_U(W)\le6S(W)^2\) without any order assumption on the
translated weight. Consequently
\(\sqrt{E_U(x^{-1}Yx)}\le5550q\).
See [HingeTurn](HingeTurn.lean) and [HingeSpin](HingeSpin.lean).

## §4. The cycle inequality

Put \(e=\sqrt{E_G(Z)}\). The two initial paths and the
joint cost estimate in [CascadeBudget](CascadeBudget.lean)
give
\[
  \|Z-Y\|_2,\ L_U(X) \ \le 246e+20480q.
\]
In detail, \(15(\sqrt{E_U(Z)}+\sqrt{E_V(Z)})+d_r(Z)\le246e\).
Use nonexpansion for the distance and the triangle inequality
for the seminorm. At the middle point the rotation tests and
the shear endpoint give \(d_x(X)\le153q\) for each of the four
remaining generators. The additional paths from §2 give
\[
 L_U(x^{-1}Yx)+L_U(Y)
   \le (15(5550+17)+20480)q\le105000q.
\]
[HeatPolar](HeatPolar.lean) now bounds \(d_x(Y)^2\) by
\(52000000\,e q + 4400000000\,q^2\). Add these four bounds
and \((157q)^2\), and divide by 36. The key conclusion is
\[
             E_G(Y)\le5780000\,e q + 2^{29}q^2.
\]
See [HingeReach](HingeReach.lean), [HingeCycle](HingeCycle.lean)
and [HingeStep](HingeStep.lean).

## §5. Nine cycles

Let \(a\) be the norm of the initial projection and
\(b_i=2^{-i}a\). Set \(q=b_{m+46}\), assume \(m\le122\),
\(\lfloor m/2\rfloor+40\le i\le m+9\) and initial energy
root at most \(b_i\). The gain bound of §4 fits
[CascadeRun](CascadeRun.lean) with \(q/128\) as its error.
After six steps the energy root is at most
\(b_{m+21}=2^{25}q\). Three more applications of the exact
gain bound give successive bounds \(14000000q,\ 9000000q\)
and \((7/4)b_{m+24}\). At each step the new root is also
at most \(e/8+2^{24}q\). Combining this with the distance
estimate, the total movement through all nine cycles is at most
\[
  282b_i+9(20480+282\cdot 2^{24})q\le284b_i.
\]
[HingeRun](HingeRun.lean) and [HingeTail](HingeTail.lean)
prove both conclusions with no rounding convention on real powers.

## §6. Five cuts and compression

Apply the original [middle-interval cut](Weighted/Middle.lean)
after each run of nine cycles. Starting at a projection of
energy root at most \(b_i\), the next projection has energy
at most
\[
                 32\,(7/4)b_{m+24}\,284b_i\le b_j^2
       \qquad(2j\le i+m+10).
\]
Take \(j=\lfloor(i+m+10)/2\rfloor\). The shortfall from
\(m+9\) is halved and rounded down. It starts below 32,
so five cuts suffice. The schedule also tracks distance to
the initial projection. The last distance is at most
\(b_{\lfloor m/2\rfloor+12}\), enough to keep positive rank
and compress the loose generator.

The initial simultaneous cut applies to the weight of norm 1.
Its displacement inputs are at most \(14\theta\) and its price
bound is §2. With \(\theta\le2^{-m-91}\), the price is at most
\(2^{-2(m+50)-2}\). The selected corner has movement at most
\(b_{\lfloor m/2\rfloor+40}\) and path budget \(b_{m+50}\).
The last run therefore starts with \(b_{m+46}\), and the last
cut leaves \(b_{m+45}\). The final energy root \(b_{m+9}\)
and the remaining tests give the hypotheses of
[Weighted.project](Weighted/Project.lean).
See [HingeSchedule](HingeSchedule.lean),
[HingeSeed](HingeSeed.lean) and [HingeExtract](HingeExtract.lean).

## §7. Verification and applications

[HingeGames](HingeGames.lean) takes \(m=117,\ g=15\) and gives
rectangular exclusion at \(2^{-208}\). The full game sizes
are those of REPORT2 §88. Subtract 26 from each exponent in
its table. The repeated games now use \(p=459\). In particular
the four-against-two bound \(1/64\) and three-against-two
bound \(1/112\) of [NEST §21](NEST.md) hold at this size.

HingePath and HingeRoot passed in 1217-96f9. That job hit a
memory limit later in an initial proof of the translated
observations. The direct expression for the linear functional
in HingeTest resolved it. HingeTest, HingeAccount, HingePot,
HingeFee, HingePrice, HingeTurn, HingeSpin, HingeReach, HingeCycle,
HingeStep, HingeRun, HingeTail, HingeSchedule, HingeSeed,
HingeExtract and HingeGames passed in 1217-c4b2. See
[batch log](p2logs/c37.txt) and [axiom output](p2logs/HingeGames.log).

## §8. Retaining the heat bounds with a smaller spectral cut

[SchurCut](SchurCut/README.md) gives the projection estimate
\[
   \tau((K/2-P)_+)\le(8/5)\tau(W(1-P)),
   \quad K=\min(X^2,3W),\qquad W=(X-s)_+^2 .
\]
In particular the upper comparison uses a completion of the
square with \(E=1-K/2\). The inequality
\((E-(1-P))E^{-1}(E-(1-P))\ge0\) controls the positive part
by the compression of \(E^{-1}-1\), whose scalar functional
calculus bound is \((8/5)W\). The [matching schedules](FluxFit/README.md)
use the resulting constants \(15/8,8/5\) with the trace
potential. They require paired exponents 68 and 65.

[HingeFlux](HingeFlux.lean) adds 50 bits for heat in both cases
and 91 for the rectangular lift in the second case. Thus
\(68+50=118\) and \(65+50+91=206\). The compressed word test
works at \(2^{-118}/173\). The finite loss exponents for §7
decrease by four and the repetition parameter is 455.
[PrismGames](PrismGames.lean) specializes the new [Prism
results](Prism/RESULTS.md) to the same radius. The two loss
exponents are \(2\cdot206+354=766\) for 50 × 61 questions
and \(2\cdot206+377=789\) for 50 × 50 questions.

SchurCut and FluxFit were checked in 1217-4792 and 1217-4e22.
Prism passed in 1217-979f and the clean run 1217-cf4b.
HingeFlux and PrismGames passed in 1217-251a. A separate
kernel replay for these extensions has not been run at this point.

## §9. Charging the smoothing defect directly

The [ATCutCost](ATCutCost/README.md) argument applies the
fourth-moment bound to the linear map \(F-F^2\) with values
in Hilbert–Schmidt space. For self-adjoint contractions \(X\),
the smoothed image has energy at most \(\beta^2\). Applying
the channel estimate again bounds \(\|F(X)-F^2(X)\|_2\)
by \(257\beta\). The squared-sum bound under
\(\sum X_i^2\le1\) is therefore
\((16/5)(257\beta)^2\le2^{18}\beta^2\). Separation gives
a common positive charge. This reduces the constant in the
stack estimate to \(2^{33}\), with the probe estimate of
[ProbeWindow](ProbeWindow/README.md).

[ATCutFit](ATCutFit/Final.lean) supplies the matching schedules
at paired exponents 67 and 63. Hence [HingeBroad](HingeBroad.lean)
uses \(67+50=117\) and \(63+50+91=204\). This takes another
four bits off the exponents for §8, with repetition parameter
451. The word threshold is \(2^{-117}/173\). Jobs 1217-7659,
1217-cc2d and 1217-36f0 cover ProbeWindow, ATCutCost and ATCutFit.
HingeBroad and [BroadGames](BroadGames.lean) passed 1217-63b7.

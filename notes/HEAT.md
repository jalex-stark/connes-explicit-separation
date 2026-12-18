# Short heat paths and a positive form

**Checked in Lean.** This note describes our estimates.
The paired estimates need 50 bits above the matching
tolerance, improving the 63 bits in [RESIDUE](RESIDUE.md)
for matching exponents at most 77.

## §1. The form of a heat power

Write \(M\) for the lazy averaging operator on matrices with
the normalized real Hilbert–Schmidt pairing. Its one-step
energy is \(E(X)=\langle X,(1-M)X\rangle\). Take \(N=2^{14}\)
and set
\[
 B(X,Z)=\langle(1-M^N)X,Z\rangle,\qquad L(X)=\sqrt{B(X,X)}.
\]
By self-adjointness and firmness of the heat powers,
\(\|X-M^NX\|_2\le L(X)\le\|X\|_2\).
The form is positive and symmetric, so Cauchy–Schwarz gives
the triangle inequality even if \(B\) has a nonzero kernel.
[HeatDefect](HeatDefect.lean) in particular gives
\(L(X)\le L(Z)+\|Z-X\|_2\).

Assume \(E(X)/200\le D(X)+q^2\) on contractions, with
\(D(X)=\|X-MX\|_2^2\). Since \(M\) preserves contractions
we can use this along the orbit. By [strong drop](ThermalStep.lean)
\[
  E(MX)+D(X)+D(MX)\le E(X).
\]
Consequently
\[
 E(MX)-200q^2\le (199/201)(E(X)-200q^2).
\]
The factor raised to \(N\) is at most \(2^{-216}\), using
\(199/201\le\exp(-2/201)\) and \(\exp(-3/4)\le1/2\).
When \(q=2^{-s},\ s\le108\), the initial energy at most one
gives \(\sqrt{E(M^NX)}\le15q\). See [HeatRoot](HeatRoot.lean).

The exact identity \(L(X)^2=\|X\|_2^2-\|M^{N/2}X\|_2^2\)
permits a shorter estimate than summing power displacements.
The first step costs at most \(2E(X)\). At the remaining steps
use [the summed norm loss](ThermalDistance.lean), starting at
\(MX\), and \(E(MX)+D(MX)\le E(X)\).
[HeatPath](HeatPath.lean) bounds the total by
\(202E(X)+400(N/2)q^2\), hence
\[
                  L(X)\le15\sqrt{E(X)}+2048q.
\]

## §2. The five cyclic averages

For a unitary \(x\), let \(d_x(X)=\|xXx^{-1}-X\|_2\).
If \(\|x^{19}-1\|_2\le\delta\) and \(X\) is a contraction then
\(d_{x^j}(X)\le\min(j,19-j)d_x(X)+2\delta\), for \(0\le j<19\).
The sum of the squared shorter lengths is 570.
Use \((z+2\delta)^2\le(16/15)z^2+64\delta^2\).
Conversely \(d_x\le d_{x^j}+d_{x^{j+1}}\) for \(0\le j<18\).
The second estimate needs no order relation. See
[HeatCircle](HeatCircle.lean).

Let \(S(X)\) be the Euclidean length of the five original
displacements. The average \(U\) over the five lists of 19
powers has energy normalized by 380. Thus
[HeatSeries](HeatSeries.lean) gives
\[
 E_U(X)\le(8/5)S(X)^2+16\delta^2,\qquad
 18S(X)^2\le1520E_U(X).
\]
In particular \(\sqrt{E_U(Y)}\le15q\) implies \(S(Y)\le138q\).

## §3. Conjugating the five displacements

Assume \(256\delta\le q\). Rotation in either direction
permutes the five entries up to displacement errors \(4\delta\),
so \(S\) grows by at most \(20\delta\). Under the inverse shear
four coordinates change by at most \(2\delta\) in the upper
bound. The remaining conjugate is close to a commutator of
commutators. The cost of this word is at most four times
the sum of four distinct displacements and hence at most
\(8S\). [HeatOrbit](HeatOrbit.lean) and
[HeatMove](HeatMove.lean) give the combined bound
\(9S+5\delta\) for an inverse shear. Rotating before and
after gives \(9S+205\delta\).

For any of the rotation and three positive shears \(x\) we
therefore have
\[
 S(x^{-1}Yx)\le1243q,\qquad
 \sqrt{E_U(x^{-1}Yx)}\le1574q
\]
when \(\sqrt{E_U(Y)}\le15q\).
The last inequality uses §2 again. See [HeatShear](HeatShear.lean).

## §4. One cycle

Let \(G\) denote the original nine entries and \(V\) the six
shears. At the input \(Z\) write \(e=\sqrt{E_G(Z)}\).
Let \(X\) be the rotation average of \(M_V^N Z\) and
\(Y=M_U^N X\). The energy decomposition of \(G\) and §2 give
\[
       \sqrt{E_U(Z)}+\sqrt{E_V(Z)}\le10e+6\delta.
\]
Indeed the sum squared is bounded by \(13/8\) times \(E_U\)
plus \(13/5\) times \(E_V\), and the latter energy is at most
the sum of the squared displacements of the three positive shears.
Thus
\[
 L_U(X),\ \|Z-Y\|_2\ \le L_U(Z)+\|Z-X\|_2
       \le 156e+4200q .
\]
For the first bound use §1. For the second use nonexpansion
of the \(U\) heat power. See [HeatJoint](HeatJoint.lean).

At the four remaining generators \(x\), the rotation average
ensures \(p=d_x(X)\le100q\). Put \(W=x^{-1}Yx-Y\).
By §1 and §3, \(L_U(W)\le(15(1574+15)+4096)q<28000q\).
Polarization and Cauchy–Schwarz for \(B_U\) give
\[
 d_x(Y)^2\le p^2+2pL_U(X)+2L_U(X)L_U(W).
\]
Here the last term controls \(2\langle X-Y,W\rangle\).
No gap estimate is needed for a noncontractive difference.
[HeatPolar](HeatPolar.lean) and [HeatCycle](HeatCycle.lean)
bound the result by \(8800000\,e q+240000000 q^2\).
The first five terms have squared sum at most \((138q)^2\).
Dividing by 36 gives the core estimate
\[
                 E_G(Y)\le2^{20}e q+2^{25}q^2.
\]

## §5. Closing the two channel conditions

Take \(s=r+31\). The last bound gives
\(\sqrt{E_G(Y)}\le3e/8+720000q\). Add 256 times this
inequality to the displacement estimate. The input coefficient
is \(156+96\le256\), and the additive term is at most
\((4200+256\cdot720000)q\). Nine cycles together cost at
most \(2^{31}q=2^{-r}\) in additive distance.

The original [fast iteration](CascadeRun.lean) applies to the
new cycle with its error parameter set to \(q/512\), since
\(2^{30}/512\ge2^{20}\), \(2^{44}/512^2\ge2^{25}\),
and \(2^{22}/512\ge4200\). This gives final energy root at most
\(2^{-(r+8)}\). The potential argument for pairing still
applies because the new path is shorter. The five-generator
channel needs only the \(U\) heat power. See
[HeatGain](HeatGain.lean) and [HeatChannels](HeatChannels.lean).

The original gap estimates cost 19 bits. Hence
[HeatApply](HeatApply.lean) proves the paired estimates whenever
\(\delta\le2^{-(r+50)}\), \(r\le77\). We only need the
rotation and shear input conditions common to the two lamp
presentations when estimating displacements. The separate
weak-gap proofs supply the two global hypotheses.

## §6. Downstream test

[HeatMatching](HeatMatching.lean) applies the paired estimates
before and after padding. [TwineScores](TwineScores.lean)
bundles the finite games for general signed and rectangular
thresholds. The transfer for the new trit game costs \(2r+209\)
in the exponent at rectangular threshold \(r\), since the
costs in [Twine](Twine/ShortMain.lean) are 30, 9 and 9.
[HeatScores](HeatScores.lean) gives 122 for the signed tuple
and 222 for the rectangular threshold with RatioFit.
[HeatSign](HeatSign.lean) and [HeatRace](HeatRace.lean)
give 121 and 221 using SignFit and RaceFit. The deductions
use \(71+50=121\) and \(67+50+104=221\). In particular the
two-unitary test works at \(2^{-121}/173\). The game bounds
are listed in [REPORT2 §88](REPORT2.md).

HeatDefect through HeatApply passed in 1217-96f9, followed by
HeatMatching, HeatScores, HeatSign and HeatRace in 1217-c4b2.
The first job was later killed during a separate weighted
calculation in HingeTest. The successful per-module logs are
under [p2logs](p2logs).

## §7. Pairing on arbitrary matrices

The argument in §5 already uses \(n=2^{14}\), but the quadratic
pairing estimate was inherited from the \(2^{21}\) schedule.
Keeping the same power in both places improves the coefficient
from \(2^{33}\) to \(2^{26}\). This estimate is homogeneous,
including on matrices outside the operator unit ball.

For \(G\), [HeatBound](HeatBound.lean) bounds the increment
of the original [potential](Accel/Potential.lean) in one cycle
by \(4\cdot 2^{14}\cdot216\,\mathcal E_G(X)\), where
\(\mathcal E_G\) is the normalized coordinate energy. Starting
at \(X\), the potential is zero. After nine cycles the pairing
is at most half the total increase. The coefficient
\(18\cdot2^{14}\cdot216=63,700,992\) is below \(2^{26}\).
The five-generator part requires only one power and uses the
same upper bound. All inequalities are for the channels used
in §5, including the same defect and trace constraints.

[HeatPair](HeatPair.lean), [HeatBound](HeatBound.lean),
[HeatTightChannels](HeatTightChannels.lean) and
[HeatTight](HeatTight.lean) passed in 1217-251a. The two
interfaces are Heat.base_tight and Heat.six_tight. This
refinement alone does not change a game exponent.

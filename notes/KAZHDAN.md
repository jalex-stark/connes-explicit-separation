# From elementary relations to the two operator gaps

**Scope.** These are my calculations. They give a way of using just the **internality theorem** of Alekseev–Liu–Thom (ALT), arXiv:2609.37761v2, [lines 150–188, 298–350](arxiv/2609.37761/final-arxiv2.tex), together with the block argument in [NORMALIZATION.md](NORMALIZATION.md). In particular the path here can bypass the external group presentation, property (T) and normalization citations in Gao–Yu–Zhi (GYZ), arXiv:2610.10248v2, [§3 lines 65–101, 139–153, 217–246](arxiv/2610.10248/03-kazhdan-compressor-pair-rezhi.tex), [§2 lines 241–277](arxiv/2610.10248/02-preliminaries-rezhi.tex). The generating relations and group idea come from GYZ. I am not claiming priority for these proofs. For prior related work the GYZ [bibliography, lines 288–297](arxiv/2610.10248/explicit_game_references.bib) lists Netzer–Thom, arXiv:1411.2488. I did not read that paper or use its data. The shear certificate below was computed here.

All gaps until the last step are for **exact** unitaries on arbitrary complex Hilbert spaces. They are lower bounds on the sum of squared displacements on the orthogonal complement of the common fixed space. They must not be read as numerical bounds on the loss of an approximately perfect game.

## 1. Three abelian groups of exponent five

Let \(U_1,U_2,U_3\) be finite abelian groups of exponent dividing five, acting unitarily. Assume for any two that all commutators between their generators commute with both groups. This holds for the three cyclic root positions \(12,23,31\) and the positive labels in GYZ by E0, E1 and E4. Reversing the order of an input pair inverts the commutator. The same argument works for all seven labels and for the unequal group sizes in [SEVEN.md](SEVEN.md).

Let \(P_i\) project onto \(U_i\)-invariants and \(Q_i=I-P_i\). I claim
\[
       (Q_i+Q_j)^2\ \ge\ (1-1/\sqrt5)(Q_i+Q_j),\qquad i\ne j.
\]
For a pair, all products of generators have central commutators within the pair, by the commutator identities. Each generating commutator \(c=[a,b]\) satisfies \(c^5=[a^5,b]=1\). Their subgroup is finite abelian. Split into its character spaces, which reduce \(P_i,P_j\). On the trivial character the pair commutes, so the claim follows from \(Q_iQ_j\ge0\).

Otherwise \(ab=\zeta ba\) for some \(a\in U_i,b\in U_j\) and primitive fifth root \(\zeta\). For \(v\) fixed by \(U_i\), the five vectors \(b^k v\) have distinct eigenvalues of \(a\), hence are orthogonal. For \(w\) fixed by \(U_j\), averaging them gives
\[
     |\langle v,w\rangle|\le \|v\|\|w\|/\sqrt5.
\]
Consequently \(\|P_i x+P_j x\|^2\le(1+1/\sqrt5)(\|P_i x\|^2+\|P_j x\|^2)\). For the positive operator \(P_i+P_j\) this implies \(P_i+P_j\le(1+1/\sqrt5)I\), giving \(Q_i+Q_j\ge(1-1/\sqrt5)I\) here. Multiply by this same positive operator to prove the claim.

With \(D=Q_1+Q_2+Q_3\), summing the three pair inequalities gives
\[
   D^2+D\ge2(1-1/\sqrt5)D,\qquad D^2\ge(1-2/\sqrt5)D.
\]
Its kernel is the common fixed space. The spectral theorem gives \(D\ge (1-2/\sqrt5)(I-P_H)\) where \(H=\langle U_1,U_2,U_3\rangle\) and \(P_H\) projects onto \(H\)-invariants. The generators in each group are simultaneously diagonalizable by the finite character decomposition. Off the fixed space of that group at least one generator contributes \(|1-\zeta^j|^2\ge(5-\sqrt5)/2>1\). Thus, summing over the chosen generators,
\[
          \sum_g\|g x-x\|^2\ge \tfrac1{10}\|x-P_H x\|^2 .             \tag{1}
\]
In GYZ the other three positive root positions already belong to \(H\) by E2 with the cyclic pairs. This proves the needed gap there. Adding redundant generators on the left only helps.

## 2. Six shears, an exact rational sum of squares

Let \(s_{ij}\) be six unitaries, close the set under inverses to give twelve **listed** elements \(S\), and let \(\Delta=12I-\sum_{s\in S}s\). Require for distinct \(i,j,k\), with \(x=s_{ij}, y=s_{jk}, z=s_{ik}\), that
\[
 [x,y]=z,\qquad [x,z]=[y,z]=1 .
\]
Moving \(x\) past \(y\) gives \([x^m,y^n]=z^{mn}\) for signs \(m,n=\pm1\). We need no torsion or braid relation. For every such tuple, the phase-two certificate gives
\[
                    \Delta^2\ge(269/1000)\Delta.                    \tag{2}
\]
The phase-one lower bound \(19/100\) follows as well. The [old calculation](shear_gap.py) is retained for reproducing that earlier result.

### Reading the certificate

Run `python3 -B root_check.py` with assertions enabled in this directory. [root_check.py](root_check.py) needs only the standard library and the two local sources [shear_gap.py](shear_gap.py) and [shear_sym.py](shear_sym.py). The output of the integer check is [here](p2logs/root-check.log).

1. Use signed letters \(1,\ldots,6\) for \(12,13,21,23,31,32\), negation for inverse. In the freely reduced ball of radius four merge the first part of each split of a cyclic rotation of a signed relator with the inverse of the second part if both fit. The signed relators are the two centralities and four commutator laws for each ordered triple. Close under inverse and under prefixing and suffixing one letter with free reductions, staying inside the ball. Every merge is a valid proof of equality. Completeness of this table as a group word algorithm is unnecessary. The representative is the first by length then letter order \(1,-1,2,-2,\ldots\). There are 6,145 classes.
2. Take the 120 nonempty representatives of length at most two. Order them by the orbit of signed coordinate changes, coordinate permutations and inverse transpose, then by ordinary signed lexicographic order. The orbit index is the rank starting at 0 of the least representative in each orbit in length then ordinary tuple order. The function `basis` specifies this order fully. Symmetry here **only orders or selects indices**. No two evaluated words are set equal by a symmetry.
3. Read [root269.tsv](root269.tsv). Its first line is \(a,b,N\) followed by the orbit indices to keep. The following rows are the integer symmetric matrix \(G\). Here \(a/b=269/1000,\ N=2000000\), with all orbits kept. For the ordered list \(u_i\) put \(v_i=u_i-I\). Multiply out
   \[
       N(\Delta^2-(a/b)\Delta)-\sum_{i,j} G_{ij}v_i^*v_j .
   \]
   First freely reduce, then collect at the representatives from step 1. Every integer coefficient vanishes, including at the identity. There is no residual to estimate.
4. Check positive definiteness by symmetric fraction-free elimination. With previous pivot \(p=1\) initially, at step \(j\) test \(q=G_{jj}>0\), replace each upper triangular trailing entry \(G_{kl}\) by \((qG_{kl}-G_{jk}G_{jl})/p\), and set \(p=q\). Test exact division every time. This is the Schur complement multiplied by the positive factor \(q/p\). Thus reversing the steps proves positivity. More explicitly, writing the current symmetric form as a square with first row \(r\) and a trailing form gives \(r^*r/q\) plus \(p/q\) times the **next** form. Starting with coefficient \(1/N\) yields a positive rational weighted sum of squares with rational coefficients. If unit weights are wanted, \(m/n\) copies in the scalar sense can be realized as \(mn\) copies scaled by \(1/n\), for positive integers \(m,n\). All 120 pivots are positive. The final determinant has 1,744 bits.

The same verification works for [root190.tsv](root190.tsv) with 84 words and \(a/b=19/100\), and [root005.tsv](root005.tsv) with 72 words and \(a/b=1/200\). For the search only, [shear_opt.py](shear_opt.py) restricts variables to symmetric pair orbits and splits the semidefinite constraint into eigenspaces of a symmetric element of the symmetry group algebra. [shear_rational.py](shear_rational.py) sets the desired rational gap, chooses free coordinates by rounding and solves exactly for the pivot coordinates in the affine equations. The checker can discard all solver outputs except the integer TSV.

### Cost on approximate tuples

Suppose the six unitaries satisfy each of the signed relators above to unsquared normalized Hilbert–Schmidt error \(\epsilon\). In `partition`, each link to a parent has a cost counting signed-law uses. It bounds the 2-error by that cost times \(\epsilon\). A cyclic shift or split costs one. Inversion and translation preserve errors by unitary invariance. Path compression adds the traversed costs and a union adds the two paths to the cost of the supplied equality. This inductive invariant gives maximum cost 16 from an input word to its final representative. In the 120-word certificate the sum of absolute freely reduced coefficients times their paths' costs, divided by \(N\), is exactly \(393573859/500000\).

Evaluate in the conjugation representation on matrices. For a contraction \(x\) and unitaries \(u,v\),
\(\|uxu^*-vxv^*\|_2\le2\|u-v\|_2\).
Hence the error when taking the quadratic form against \(x\) is at most twice the preceding weighted cost times \(\epsilon\). Before collecting, the Gram form remains positive. In particular
\[
   \|\Delta x\|_2^2\ge(269/1000)\langle\Delta x,x\rangle-2^{11}\epsilon .
\]
This is a uniform finite estimate on contractions. In the exact case the kernel of \(\Delta\) is the common fixed space by the displacement formula, so the spectral theorem gives the indicated gap on its orthogonal complement.

## 3. Compressors and the full gap

Here is a useful shortcut. Let \(L\) be generated as a **group** by elements \(s\) such that \(sHs^{-1}\le H\). For any unitary representation let \(P_H,P_L\) project to the indicated fixed subspaces. For \(\xi\) fixed by \(L\), the vector \(s^{-1}P_H\xi\) is \(H\)-fixed and at exactly the same distance from \(\xi\) as \(P_H\xi\). Uniqueness of the nearest point gives \(s^{-1}P_H\xi=P_H\xi\). Thus \(P_H\) preserves the \(L\)-fixed space and, by self-adjointness, its orthogonal complement. So the projections commute and \(P_HP_L\) is projection onto the common fixed space. In particular
\[
       I-P_HP_L\le(I-P_H)+(I-P_L).
\]
Therefore the concatenated tuples have at least the smaller of their two gaps. **No normality of \(H\)** and no negative coefficient labels are needed. This argument takes place on a Hilbert space. It does not say that one-sided conjugation of subalgebras in a finite von Neumann algebra is automatically equality.

In GYZ take \(H\) as in section 1 and \(L\) generated by the six shears. The positive shear formulas give compression of \(H\). The tuple of all 24 positive or zero labels and all six shears has displacement gap at least \(1/10\), by (1) and (2). This works in *any* image satisfying these relations, even when names coincide.

For [SEVEN.md](SEVEN.md), the three cyclic shears \(t,u,v\) generate all six, the others being pair commutators. The sum of squared displacements for the six is at most 17 times the sum for the three. Indeed \(d_{[g,h]}\le 2(d_g+d_h)\) for \(d_g=\|g\xi-\xi\|\), and each cyclic name occurs in two commutators. Thus the cyclic triple has gap \(269/17000\). The order-three rotation normalizes this shear group and on its own has gap 3 by the two nontrivial cube roots of unity. Applying the projection argument with the shear group first permits adjoining the rotation without changing the lower bound \(269/17000\). Each of the three cyclic shears and the rotation compresses the five-generator \(H\). Applying the argument again gives gap \(269/17000>1/100\) on the **nine** generators for the full group.

## 4. Passing to the analytic input

Represent the generated group by conjugation on \(L^2(M)\), for \(M\) a tracial matrix ultraproduct. The displacement by \(u\) is \(\|[u,x]\|_2\). On bounded \(x\), the invariant projection is \(E_C(x)\) for the relative commutant \(C\). One proof takes the unique least-norm element in the closed convex hull of its unitary orbit in \(L^2\). It is fixed by the group and has the same inner products with fixed vectors as \(x\). The operator-norm ball is \(L^2\)-closed there, for example by weak-star compactness and testing against bounded trace vectors. This element belongs to \(C\) and is the orthogonal projection onto \(L^2(C)\).

In ALT's \(1/(4h)\) normalization the lower bounds are at least \(1/1200\) for each of the two GYZ tuples and at least \(1/2400\) for each of the two smaller tuples. Taking adjoints of the compressors leaves the energies and commutants unchanged. Apply **ALT internality** to both tuples. We now have the exact hypotheses of [NORMALIZATION.md](NORMALIZATION.md), with \(A\) the commutant of \(H\) and the second algebra the commutant of the full tuple. The conclusion is the required normalization and hence the vanishing commutator word.

Sections 1–4 are a paper argument with the finite rational verification of (2). They do not amount to a Lean proof of internality. A strong reason to retain the outside theorem is that (1) and (2) give an operator gap in the quotient. The finite lifts may have many nearly invariant vectors on small subspaces and the same gaps need not hold there. Moving from a gap on the quotient to internal matrix algebras is a separate substantive step.

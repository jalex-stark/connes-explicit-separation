# From internal commutants to normalization by a block-size calculation

[KAZHDAN.md](KAZHDAN.md) derives the two needed spectral gaps directly. [SEVEN.md §1](SEVEN.md) applies the argument below to a smaller set of generators.

**Source boundary.** Gao–Yu–Zhi, arXiv:2610.10248v2, [§2, lines 215–277](arxiv/2610.10248/02-preliminaries-rezhi.tex), states the normalization result, attributing the key implication to Thom, arXiv:2609.27795, Thm. 1.2. Alekseev–Liu–Thom (ALT), arXiv:2609.37761v2, [lines 150–218](arxiv/2609.37761/final-arxiv2.tex), gives internality and cites the same implication. I have not read Thom's paper. Below is my derivation from the two internality conclusions, including a finite estimate. There may be overlap with that paper. I make no claim about originality. This does **not** prove ALT's internality theorem.

Let \(M\) be a tracial matrix ultraproduct and \(S\) a nonempty finite family of unitaries. Suppose

1. \(A=[A_n]_\omega\) and \(B=S'\cap M=[B_n]_\omega\) are internal unital star algebras, with \(B\subseteq A\).
2. \(UAU^*\subseteq A\) for each \(U\in S\).

**Claim.** Every inclusion in 2 is equality. A crucial point is that we need not assume \(B_n\subseteq A_n\) at any coordinate.

For the application take \(A=\pi(H)'\cap M\), use as \(S\) the adjoints of images of a finite generating family of compressors of \(H\) in \(Q\), and \(B=\pi(Q)'\cap M\). Indeed \(tHt^{-1}\le H\) implies \(\pi(t)^* A\pi(t)\subseteq A\). The positive and zero root generators of \(H\) and the six positive shears suffice in [GYZ §3, lines 202–246](arxiv/2610.10248/03-kazhdan-compressor-pair-rezhi.tex). Both groups have (T) by that proposition, so ALT gives both internalities. More generally finite generation of \(Q\) and generation as a group by the semigroup suffice to extract a finite subfamily. The claim gives normalization by all of \(Q\).

## 1. A one-sided estimate in a single matrix

In \(M_d\) use normalized \(\|X\|_2^2=\mathrm{Tr}(X^*X)/d\), ordinary Frobenius norm \(\|\cdot\|_{\rm F}\), and trace-preserving conditional expectation \(E_A\), the orthogonal projection onto \(A\). For a unitary \(V\) define
\[
  D_A(V)=\mathbb E_{a\in\mathcal U(A)}
       \mathrm{dist}_2(VaV^*,A)^2,\qquad
  r_A(V)=\sup_{a\in\mathcal U(A)}\mathrm{dist}_2(VaV^*,A).
\]
The expectation is Haar probability. Then
\[
       \sqrt{D_A(V)}\le r_A(V)\le2\sqrt{D_A(V)}.             \tag{2}
\]
For the upper bound write \(a=(ab)b^*\), approximate the two conjugated factors by their expectations (contractions), telescope, average over \(b\), and use Cauchy–Schwarz. The supremum over the unit ball is the same as over unitaries, since each contraction is an average of two unitaries by polar extension and scalar functional calculus in each finite block.

Use the finite-dimensional decomposition
\[
 A=\bigoplus_i (M_{a_i}\otimes I_{b_i}),\qquad
 z_i=\text{its block projections},\qquad \xi_i=\log(a_i/b_i).
\]
Write
\[
 P_{ij}(V)=d^{-1}\|z_j V z_i\|_{\rm F}^2,
 \quad
 F_{ij}(V)=\mathbb E_{a\in\mathcal U(A)}
   \|E_{A_j}(V z_i a V^*)\|_2^2 ,
\]
where \(E_{A_j}\) projects onto the \(j\)-th summand. Both marginals of \(P\) are \(\mathrm{Tr}(z_i)/d\). The \(F\)'s give the retained squared norm. Cross terms for different \(i\)'s vanish by independent scalar phases. Thus \(D_A(V)=\sum_{ij}(P_{ij}-F_{ij})\). Moreover
\[
       0\le F_{ij}(V)\le P_{ij}(V),\qquad
       F_{ji}(V^*)=e^{\xi_i-\xi_j} F_{ij}(V).                \tag{3}
\]

The inequality follows by first compressing to \(z_j\) and using that \(z_j V z_i\) is a contraction on one side of \(a\), with the Frobenius bound on the other. For the equality, in the **unnormalized** Hilbert–Schmidt space take the orthonormal basis \(E_{kl}\otimes I_{b_i}/\sqrt{b_i}\) of \(A_i\). Haar entries on \(U(a_i)\) have covariance \(1/a_i\) times the identity, by row and column phase and permutation symmetries. Thus \(F_{ij}(V)\) is \(b_i/(d a_i)\) times the sum of squares of the matrix coefficients of
\[
         E_{A_j}\,\mathrm{Ad}(V)|_{A_i}:A_i\longrightarrow A_j .
\]
The reverse map is its Hilbert-space adjoint. Its factor is \(b_j/(d a_j)\), proving (3).

Put \(g(t)=(1-e^{-t})_+\). Since the reverse \(F\) is at most the reverse \(P\), which is the transpose of \(P\), (3) gives
\[
 \begin{aligned}
 \sum P_{ij}(V)g(\xi_i-\xi_j)&\le D_A(V),\\
 D_A(V^*)&\le D_A(V)+\sum P_{ij}(V)g(\xi_j-\xi_i).       \tag{4}
 \end{aligned}
\]
Indeed when \(\xi_i>\xi_j\) the forward \(F\) is at most \(e^{\xi_j-\xi_i}P\). In the opposite direction the drop in retained norm is bounded by \(P g(\xi_j-\xi_i)\). A small one-sided error therefore prohibits significant **decreases** of block size ratio, up to a small mass. It need not prohibit increases, because the range of \(\xi\) grows with matrix size. See §5.

## 2. A finite two-algebra estimate

Now take any unital matrix subalgebra \(B\) in this matrix, with minimal **central** projections \(f_k\). Suppose \(S\subset\mathcal U(B')\). Use the following finite parameters.
\[
 \begin{aligned}
 \eta&=\sup_{v\in\mathcal U(B)}\mathrm{dist}_2(v,A),\\
 \rho&=\max_{U\in S}r_A(U)+2\eta,\\
 \gamma&=\sup\{\mathrm{dist}_2(y,B):\|y\|_{\rm op}\le1,\
                    \max_{U\in S}\|[U,y]\|_2\le4\rho\}.
 \end{aligned}
\]
Then for every \(U\in S\),
\[
 r_A(U^*)\ \le\
   2\left(\sqrt{\rho^2+2\sqrt{6(16\rho^2+(\gamma+4\rho)^2)}}+2\eta\right).      \tag{5}
\]
The point of the estimate is uniformity in dimension, number and shape of blocks. We are **not** given an effective small \(\gamma\) for arbitrary finite lifts of the defining group relations.

### Separating the central blocks without commuting partitions

In this paragraph \(V\) can be any element of \(S\), the identity, or any unitary in \(B\). Each commutes with the \(f_k\). For independent uniform signs let \(W=\sum_k\varepsilon_k f_k\). Then \(\sqrt{D_A(VW)}\le\rho\). For \(V\in S\), approximate \(W a W^*\) by \(E_A(W)a E_A(W)^*\) at cost \(2\eta\), then use the contraction version of \(r_A(V)\). When \(V\in\mathcal U(B)\), \(VW\) itself is in \(\mathcal U(B)\).

Define
\[
 p_{ij,k}=d^{-1}\|z_j V f_k z_i\|_{\rm F}^2,
 \qquad m_{ik}=d^{-1}\mathrm{Tr}(z_i f_k).
\]
For fixed \(k\) both marginals are \(m_{\cdot k}\), by unitarity and \(V f_k=f_k V\). Independent signs give
\(\mathbb E_W P_{ij}(VW)=\sum_k p_{ij,k}\).
This step avoids any unjustified identification of \(\sum_k p_{ij,k}\) with \(P_{ij}(V)\). The two block partitions need not commute. By (4),
\[
             \sum_{i,j,k} p_{ij,k}\,g(\xi_i-\xi_j)\ \le\ \rho^2 .              \tag{6}
\]

### Conditional medians and a central approximation

For every \(k\), choose a weighted median \(c_k\) of \(\xi_i\) under \(m_{\cdot k}\). Let
\[
   h_{ik}=\max(-1,\min(1,\xi_i-c_k)),\qquad
   H_k=\sum_i h_{ik} z_i,\qquad Y=\sum_k f_k H_k f_k .
\]
All these operators are contractions and the same \(Y\) works for all \(V\). By stationarity in each \(k\), the mean absolute difference of \(h\) equals twice the mean of its positive part. Also
\((h_{ik}-h_{jk})_+\le2\min((\xi_i-\xi_j)_+,1)\le2g(\xi_i-\xi_j)/(1-e^{-1})\).
Bounding squared differences by twice absolute differences and using (6) gives
\[
 \sum_k\|[Vf_k,H_k]\|_2^2
   =\sum_{i,j,k}p_{ij,k}|h_{ik}-h_{jk}|^2
   \le16\rho^2.                                                              \tag{7}
\]
Compress each commutator by \(f_k\) on both sides and sum the orthogonal blocks to see \(\|[V,Y]\|_2\le4\rho\). Taking \(V\in S\) gives \(\mathrm{dist}_2(Y,B)\le\gamma\). Taking all \(V\in\mathcal U(B)\) and averaging gives an approximation to \(Y\) in \(B'\) within \(4\rho\). Equivalently average \(E_B Y\) under \(\mathcal U(B)\). It moves by at most \(4\rho\) since \(E_B\) is bimodular and 2-contractive. Thus
\[
     \left\|Y-\sum_k \mu_k f_k\right\|_2\le \gamma+4\rho
\]
for real \(\mu_k\). We only used the **center** of the second algebra for the final approximation.

Taking \(V=1\) in (7) controls the lost off-block parts. Orthogonality gives
\[
 \begin{aligned}
 \sum_{i,k}m_{ik}|h_{ik}-\mu_k|^2
 &= \sum_k\|(H_k-\mu_k) f_k\|_2^2\\
 &= \sum_k\|(1-f_k)H_k f_k\|_2^2+
             \left\|Y-\sum_k\mu_k f_k\right\|_2^2\\
 &\le 16\rho^2+(\gamma+4\rho)^2=:L .
 \end{aligned}
\]
At least half the mass in each conditional distribution has \(h_{ik}\) of opposite weak sign to \(\mu_k\). Hence \(\sum m_{ik}|\mu_k|^2\le 2L\), and \(\sum m_{ik}h_{ik}^2\le6L\).

### The reverse bound

For \(V=U\in S\), the two conditional marginals and Cauchy–Schwarz give
\[
 \sum p_{ij,k}g(\xi_j-\xi_i)
  \le\sum p_{ij,k}(|h_{ik}|+|h_{jk}|)
  \le 2\sqrt{6L}.
\]
Indeed \(g(t)\le\min(|t|,1)\), and truncated distance satisfies the triangle inequality through \(c_k\). Average the second inequality of (4) for \(UW\). Some choice of signs satisfies \(D_A((UW)^*)\le\rho^2+2\sqrt{6L}\). For that choice,
\[
 U^*aU=W\big((UW)^*a(UW)\big)W^*.
\]
Project the inner term onto \(A\) and replace \(W\) by \(E_A W\) at additional cost \(2\eta\). The triangle inequality in \(L^2\) of the Haar variable gives \(\sqrt{D_A(U^*)}\le\sqrt{D_A((UW)^*)}+2\eta\). Applying (2) proves (5).

## 3. Passing to the ultraproduct

Here \([A_n]_\omega\) consists of classes of uniformly bounded sequences in the indicated algebras. A bounded sequence represents an element there exactly when its 2-distance to \(A_n\) tends to zero along \(\omega\), by applying the expectations.

For each \(U\in S\), take unitary lifts. One can first lift boundedly and apply polar extension since the unitarity errors are 2-null. The lifts commute approximately **uniformly** with \(\mathcal U(B_n)\) in 2-norm. Otherwise maximizing unitaries would give an element of \(B\) not commuting with \(U\). Haar averaging puts the lifts near \(B_n'\). Use a unitary polar extension **inside** the finite-dimensional \(B_n'\) to get lifts in \(B_n'\) exactly. Indeed the average is a contraction close in 2-norm to the original unitary, so its squared singular values tend to one in normalized 2-norm, sufficient for the extension.

With these lifts \(\eta_n\to_\omega0\) by \(B\subseteq A\), and \(r_{A_n}(U_n)\to_\omega0\) by \(UAU^*\subseteq A\), both by the same maximizing-sequence argument. Hence \(\rho_n\to_\omega0\). Also \(\gamma_n\to_\omega0\). Otherwise a sequence of maximizing contractions would commute with every \(U\in S\) in the quotient and yet stay away from \(B=[B_n]_\omega\), contradicting its definition as \(S'\cap M\). Finiteness of \(S\) makes the maxima legitimate here. Apply (5) to get \(U^* A U\subseteq A\). This is the missing reverse inclusion.

## 4. Why this relates to the tensor hypothesis

A block \(M_a\otimes I_b\) has a matrix size and a multiplicity. The scalar \(\log(a/b)\) adds under a tensor product of two such blocks. Its exponential appears in the **exact forward/reverse ratio** in (3). This is an elementary tensor calculation with a specified subalgebra, its ambient trace and its multiplicity spaces. It gives useful directional information that ordinary tensor rank of a probability table does not see. The median step also shows why just finding an additive quantity is insufficient. A small exceptional mass can carry an arbitrarily large change in that quantity. Here the second internal algebra and its defining commutant condition control that problem.

## 5. Failure of the one-algebra argument and finite checks

Take \(n\) sectors of dimension \(2^n\), indexed by \(k=0,\ldots,n-1\), each with coordinates indexed by \(n\) bits. In sector \(k\) let \(A_n\) consist of diagonal functions of just the first \(k\) bits, independently by sector. Shift sectors cyclically by \(U_n:k\mapsto k+1\), keeping the bits. The forward image is in \(A_n\) except on the wrap sector, so \(r_{A_n}(U_n)\le1/\sqrt n\). But for the reverse shift, use the sign of bit \(k\) in sector \(k\ge1\) and 1 in sector zero. Its shifted image has zero expectation on the first \(n-1\) sectors, giving reverse distance at least \(\sqrt{1-1/n}\). Thus an internal algebra can be carried **properly** into itself by a trace-preserving inner conjugation in a tracial matrix ultraproduct. This example drops the second-commutant hypotheses. It does not refute the two-algebra claim.

[normalize.py](normalize.py) checks the two transition matrices, the reversed ratio, random-phase decomposition, conditional marginals, projected gradient and variance identities with independent block partitions. [normalize.log](normalize.log) records 64 complex-unitary and 32 median tests and the shift's average squared losses \((1-2^{1-n})/n\) and \((n-1)/(2n)\). The latter follow since the mean squared projection of independent Haar phases on a coarser cell is the reciprocal of the number of equal fine subcells. No finite experiment establishes internality or a dimension-independent tolerance for the group relators.

## 6. Phase two. A linear bound and finite averaging

This section strengthens (5). It also gives details of the averaging, the limiting argument and which algebra is involved at each step. Keep the assumptions and notation of §2. In particular, \(B\) is an arbitrary **unital** matrix star subalgebra, \(S\ne\varnothing\) is finite and each member of \(S\) commutes with \(B\). Then
\[
 \boxed{\quad r_A(U^*)\ \le\ 2\left(\sqrt{28\rho^2+2(\gamma+4\rho)^2}
                                  +2\eta\right)
              \ \le\ 24\rho+4\gamma+4\eta .\quad}                  \tag{8}
\]
Unlike the argument through (5), the last estimate is linear in the three distances. The proof centres the clipped statistic by its mean and pays for hitting a cutoff with its **squared** size. All quantities use normalized trace on the ambient space.

### 6.1. Finite-dimensional details

Here is a version of the preliminaries with all the averaging maps made explicit. We use the finite matrix structure theorem, the spectral theorem and compactness in finite dimensions. In a unital matrix star subalgebra the minimal central projections split the identity. In a central summand, choose a maximal orthogonal set of minimal projections of the algebra. Their sum is the summand unit by taking a spectral projection in any nonzero complement. Each minimal corner is scalar, by spectral decomposition of selfadjoints. Any nonzero rectangle between two minimal projections contains a partial isometry between them by scaling, since both squared absolute values are scalar on the corresponding corners. Equivalence by such partial isometries is transitive by multiplication. The sum of any equivalence class is central since the other rectangles are zero. Thus all the minimal projections in a summand are equivalent. Use partial isometries from one fixed projection to identify their ranges with a common \(b\)-space. Multiplying by these identifications reduces every algebra rectangle to a scalar on that space. Conversely the products of the identifications and their adjoints give every matrix unit tensored with \(I_b\). This proves the displayed block form of §1 and, by commuting with matrix units, the commutant form \(\bigoplus_i I_{a_i}\otimes M_{b_i}\).

For a block algebra \(D\), averaging conjugations by its unitary group is the trace-orthogonal projection onto \(D'\). Indeed the average is invariant by left translation, hence commutes with all unitaries and so with \(D\). Its pairing with each member of \(D'\) is unchanged by cyclicity. One can replace this average **exactly** by a finite one, taking independent signed permutation matrices in the matrix factors of \(D\). Diagonal signs remove all inter-block and off-diagonal matrix-factor entries. Permutations average the remaining diagonal entries. This is precisely \(I_{a_i}\) tensored with the partial normalized trace on the \(a_i\)-factor. Exchanging \(D,D'\) gives \(E_D\) by the commutant form. Both projections are contractive in operator norm by averaging, in 2-norm by orthogonality, trace preserving and bimodular over their ranges by the formula. The Haar expectation defining \(D_A(V)\) in §1 has the same value under independent signed permutations. In each block
\[
  \mathbb E\,\overline{u_{kl}}u_{mn}=\mathbf1_{k=m}\mathbf1_{l=n}/a_i,
  \qquad \mathbb E\,u_{kl}=0
\]
by the independent row signs and the uniform permutation. The same formulas hold under Haar by row and column sign and permutation symmetries. The quadratic expectation uses only these covariances. The proof of (2) uses Haar to make \(ab\) uniform for arbitrary \(a\). Alternatively compute that the covariance of \(ab\) is the same as that of \(b\) for any fixed unitary \(a\), by \(aa^*=I\). The same proof then works with finite averages alone.

For clarity, for \(a,b\) unitaries of \(A\), denote \(T(a)=VaV^*\). In approximating \(T(a)=T(ab)T(b)^*\) by \(E_A T(ab)\,(E_A T(b))^*\), the first error is bounded by \(\|(1-E_A)T(ab)\|_2\) and the second by \(\|(1-E_A)T(b)\|_2\). The sum of their averages is at most \(2\sqrt{D_A(V)}\). For a block contraction \(x\) write \(x=u|x|\) with a unitary completion \(u\) in the block. The average of \(u(|x|\pm i\sqrt{1-|x|^2})\) is \(x\). Both are unitaries. Doing this simultaneously in all summands gives the unit-ball version of the bound.

With \(T_{ij}=E_{A_j}\operatorname{Ad}(V)|_{A_i}\), the orthonormal matrix-unit coordinates of \(z_i a\) have covariance \(b_i/a_i\) in unnormalized Hilbert–Schmidt norm. Consequently \(F_{ij}(V)=(b_i/(d a_i))\|T_{ij}\|_{\rm HS}^2\). For \(V^*\) in the reverse rectangle the coefficient matrix is the conjugate transpose, since for \(x\in A_i,y\in A_j\)
\(\mathrm{Tr}(y^* VxV^*)=\mathrm{Tr}((V^*yV)^* x)\).
Writing \(C=z_j V z_i\), the projected term is \(E_{A_j}(CaC^*)\), so its unnormalized norm is at most \(\|C\|_{\rm F}\) by \(\|aC^*\|_\infty\le1\). This proves (3) including both mass bounds. The independent zero means remove the \(i\ne i'\) cross terms. Summing over the orthogonal targets \(j\) now gives the identity for \(D_A(V)\) and (4).

### 6.2. The stationary estimate

In (6) the marginals need no commutation between \(z_i\) and \(f_k\). In fact
\[
 \sum_j p_{ij,k}= \tau(z_i f_k z_i)=m_{ik},\qquad
 \sum_i p_{ij,k}=\tau(z_j V f_k V^* z_j)=m_{jk}.
\]
Also \(\mathbb E\,\varepsilon_k\varepsilon_\ell=\mathbf1_{k=\ell}\), so expanding the squared norm of \(z_j V W z_i\) gives exactly the sum over \(k\). For \(V\in S\), replacing \(W a W^*\) by \(E_A(W)aE_A(W)^*\) does give a contraction of \(A\), and its error is at most \(2\eta\). For \(V\in\mathcal U(B)\) apply the same replacement to \(VW\) itself. These facts prove (6) with the same \(\rho\) for all \(V\) needed below.

Write \(h(x,c)=\max(-1,\min(1,x-c))\). Choose \(c_k\) so that
\(\sum_i m_{ik}h(\xi_i,c_k)=0\).
The sum is continuous in \(c_k\), taking opposite weak signs at the endpoints \(\pm(1+\sum_i|\xi_i|)\). Let \(h_i=h(\xi_i,c_k)\), \(h_j=h(\xi_j,c_k)\) for a fixed \(k\), \(u=h_i-h_j\), \(g_{ij}=g(\xi_i-\xi_j)\). Then
\[
 u_+\le3g_{ij},\qquad
 u^2+2u\le12g_{ij},\qquad
 g_{ji}+u\le 3g_{ij}+h_i^2+h_j^2 .                                \tag{9}
\]
For \(u>0\), \(u\le\min(2,\xi_i-\xi_j)\). The bound \(e^{\xi_i-\xi_j}\ge1+u\) gives \(u\le(1+u)g_{ij}\). For the second inequality use \(u^2+2u\le4u_+\) on \([-2,2]\). For the third, \(g_{ji}\le(-u)_++h_i^2+h_j^2\), since if either endpoint saturates, its square pays the whole cost, and otherwise \(1-e^{-t}\le t\) with the original, unclipped difference. Now add \(u\). This last use of stationarity is what avoids taking the extra square root in §2.

Multiply (9) by \(p_{ij,k}\) and sum. The terms linear in \(u\) vanish since the marginals agree separately for every \(k\). Thus the bound in (7) improves to \(12\rho^2\), and
\[
    \sum_{ijk}p_{ij,k}g_{ji}\le3\rho^2+
                   2\sum_{ik}m_{ik}h(\xi_i,c_k)^2.                 \tag{10}
\]
For the operator step form \(H_k,Y\) as in §2 with these new centres. The commutator \([Vf_k,H_k]\) has \(ji\)-rectangle \((h_i-h_j)z_jV f_k z_i\). The \(ji\)-rectangles are orthogonal for distinct ordered pairs by trace cyclicity. Its \(f_k,f_k\) compression is \([V,f_k H_k f_k]\), and these compressions are orthogonal over \(k\). Thus \(\|[V,Y]\|_2\le\sqrt{12}\rho\le4\rho\). Furthermore \(Y\) is a selfadjoint contraction since the compressed summands occupy disjoint corners. The definition of \(\gamma\) implies \(\|Y-E_B Y\|_2\le\gamma\). Averaging \(E_B Y\) over unitaries of \(B\) gives \(Z=\sum_k\mu_k f_k\in B\cap B'\) at distance at most \(4\rho\) from \(E_B Y\), since \([V,E_B Y]=E_B[V,Y]\) for such \(V\). The \(\mu_k\) are real. Orthogonality even gives \(\|Y-Z\|_2^2\le\gamma^2+16\rho^2\), though the triangle bound suffices here.

Apply the calculation for \(V=1\) to control \(\sum_k\|(1-f_k)H_k f_k\|_2^2\) by \(12\rho^2\). Indeed these are corners of \([f_k,H_k]\) up to sign. Left multiplication by \(1-f_k\) and \(f_k\) splits \((H_k-\mu_k) f_k\) into orthogonal terms. By our choice of the zero means,
\[
 \begin{aligned}
  \sum_{ik} m_{ik} h(\xi_i,c_k)^2
  &\le \sum_{ik} m_{ik}(h(\xi_i,c_k)-\mu_k)^2\\
  &= \sum_k\|(1-f_k)H_k f_k\|_2^2+\|Y-Z\|_2^2\\
  &\le 12\rho^2+(\gamma+4\rho)^2 .
 \end{aligned}
\]
The first inequality drops \(\sum_{ik}m_{ik}\mu_k^2\), since the cross term is zero. In (10) take \(V=U\) and apply the reverse inequality in (4) to \(UW\), then average. This bounds \(\mathbb E_W D_A((UW)^*)\) by \(28\rho^2+2(\gamma+4\rho)^2\). At least one sign choice attains at most that average. For each \(a\in\mathcal U(A)\), conjugating the best approximation of \((UW)^*a(UW)\) back by \(W\) and replacing \(W\) by \(E_A W\) costs at most \(2\eta\) extra. Take the root mean square over \(a\), use Minkowski and (2). This proves (8) since
\(\sqrt{28\rho^2+2(\gamma+4\rho)^2}\le 6\rho+ 2(\gamma+4\rho)\)
and the sharper \(12\rho+2\gamma\) follows directly by squaring and using \(\rho,\gamma\ge0\).

### 6.3. Full passage to the quotient

Let \(d_n\ge1\) and \(\omega\) be a nonprincipal ultrafilter. Equality of bounded representatives means that their 2-distance tends to zero along \(\omega\). This is compatible with products by the inequalities \(\|xy\|_2\le\|x\|_\infty\|y\|_2\) and \(\|xy\|_2\le\|y\|_\infty\|x\|_2\). For any coordinate algebra the image of the bounded product is exactly the set of bounded classes with distance tending to zero, since the expectations preserve boundedness and realize the least distance.

Write \(S=\{u^1,\ldots,u^h\}\), \(1\le h<\infty\), and choose bounded representatives \(x_n^j\). Since \(u^j\) is unitary, \(\|(x_n^j)^*x_n^j-I\|_2\to_\omega0\). Complete polar parts to unitaries \(v_n^j\), which represent the same elements since \(|s-1|\le|s^2-1|\) for singular values \(s\ge0\). For each \(j,n\) choose a unitary \(b_n^j\in B_n\) maximizing \(\|[v_n^j,b]\|_2\). It exists by compactness. The \(b_n^j\) form a bounded sequence in \(B\), so the maximum tends to zero by \(B=S'\cap M\). Averaging \(v_n^j\) under conjugation by \(B_n\) produces \(w_n^j=E_{B_n'}v_n^j\) with \(\|v_n^j-w_n^j\|_2\) at most this maximum. A polar completion \(U_n^j\) in \(B_n'\) is also a nearest unitary among **all** ambient unitaries. Indeed, after a singular value decomposition the real trace pairing with any unitary is bounded by the sum of the singular values, which the polar completion attains. The completion exists in the subalgebra by the block form above. Thus \(\|v_n^j-U_n^j\|_2\le2\|v_n^j-w_n^j\|_2\to_\omega0\). In particular all new lifts commute exactly with \(B_n\).

For \(\eta_n\), choose unitary maximizers in \(B_n\) for distance to \(A_n\). The resulting sequence belongs to \(B\subseteq A\), so \(\eta_n\to_\omega0\). For each \(j\), choose unitary maximizers in \(A_n\) for \(r_{A_n}(U_n^j)\). The class of their conjugates belongs to \(A\) by the assumed inclusion, so \(r_{A_n}(U_n^j)\to_\omega0\). Taking the maximum over the fixed finite tuple proves \(\rho_n\to_\omega0\). For \(\gamma_n\) the admissible set is a nonempty closed subset of a finite-dimensional compact unit ball. Choose a maximizing \(y_n\). Every commutator with \(U_n^j\) has norm at most \(4\rho_n\), so \((y_n)_\omega\in S'\cap M=B\) and \(\gamma_n\to_\omega0\). None of these arguments interchanges the ultralimit with an unbounded family of test vectors.

Apply (8) at each coordinate. The reverse suprema tend to zero along \(\omega\) for every \(j\). For an arbitrary \(a\in A\), choose bounded representatives in \(A_n\), say of norm \(\le C\) with \(C\ge1\). By the unit-ball version of the supremum, the distance of \((U_n^j)^*a_n U_n^j\) from \(A_n\) is at most \(C r_{A_n}((U_n^j)^*)\). Hence \((u^j)^* A u^j\subseteq A\), which after conjugation gives the required equality. This completes the proof given the two internal algebras.

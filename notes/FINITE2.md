# A finite tolerance by reconstruction on overlapping subspaces

**Phase two, mathematical argument.** This is my proof for the [four-coordinate games](SQUARES.md). Its finite-dimensional estimates can be checked independently of the Lean project. I give the calculations because the quantitative improvement hinges on the order of two steps. Machine-checked parts, any corrections and outstanding work are tracked in [REPORT2.md](REPORT2.md).

## 1. Statement and sources

Use the normalized 2-norm \(\|X\|_2^2=\operatorname{Tr}(X^*X)/d\), with \(d\ge1\) the **original** size even on rectangular maps and larger spaces. Write \(\tau=\operatorname{Tr}/d\) on all these spaces. Distances, unless squared explicitly, are unsquared. All contractions use the operator norm. For a tuple \(U=(u_j)_{j=1}^h\) of unitaries put
\[
 d_g(x)=\|gx-xg\|_2,\qquad E_U(x)=(4h)^{-1}\sum_j d_{u_j}(x)^2,\qquad
 \pi_g(x)=gxg^* .
\]
The square root of the energy is a seminorm dominated by the 2-norm. The displacements of \(g\) and \(g^{-1}\) agree, and the displacement of a product is at most the sum. Throughout, brackets in group equations denote multiplicative commutators.

**Claim.** Define \(b,c,z,d_1,e_0,u,v,p,q\) as in [SQUARES §5](SQUARES.md), writing \(d_1={}^r c\) to distinguish it from the dimension. Suppose unitaries \(a,r,t,y\) satisfy each of
\[
\begin{gathered}
 a^{19}=r^3=[r,a]=[r,b]=[c,d_1]=[z,a]=[z,r]=1,\\
 [[a,b],a]=[[a,b],b]=[t,p]=[u,p]=1,\quad [q,p]=u,\\
 [t,a]=[t,b]=[t,c]=[t,e_0]=1,\qquad {}^t d_1=[[c,a],[b,d_1]]
\end{gathered}
\]
within \(\delta=2^{-19000}\) (the first two strings mean each term is within \(\delta\) of 1). Then
\[
                 \|[d_1,{}^t z]-I\|_2\le 1/2.                      \tag{1}
\]
Consequently [SQUARES §§3–5](SQUARES.md) give
\[
           \omega_{\rm co}=1,\qquad 1-\omega_q\ \ge\ 2^{-152224} . \tag{2}
\]
This claim concerns crown71 and crown78. It is a lower bound, many orders of magnitude below their achievable finite losses. It is a paper result, with independent kernel verification still in progress.

### Sources and differences from the draft

* Gao–Yu–Zhi (GYZ), [§3, lines 65–101 and 202–246](arxiv/2610.10248/03-kazhdan-compressor-pair-rezhi.tex), is the source of the geometric compressor idea. The letters, signs, prime, constants and test are changed here.
* The analytic source is Alekseev–Liu–Thom (ALT), [arXiv 2609.37761v2](arxiv/2609.37761/final-arxiv2.tex). Their [lines 150–191](arxiv/2609.37761/final-arxiv2.tex) concern internality under an ultraproduct spectral gap. Line ranges below refer to that file. We use their projection improvement, minimum-rank selection, resolvent potential, pruning and rectangle methods with explicit finite estimates. None of the finite error scales here are quoted from their theorem.
* The [previous draft](FINITE.md) followed the route of making the range of the stacked map block diagonal before pruning. Its diagonal rescaling accounts for the double exponential. Here we **prune and reconstruct on the direct sum of overlapping subspaces**. Two sets of random signs transfer the smoothing bounds to this larger space. Only at the end do we move an algebra back. A rank mismatch is handled inside a single matrix summand. Also, we use a spectral interval test with the smoothing map, dispensing with a small idempotence error on the entire operator unit ball. These changes give a power dependence on the target precision at fixed input gap.
* [KAZHDAN §2](KAZHDAN.md) supplies an integer Gram matrix and a verifier. [NORMALIZATION §6](NORMALIZATION.md) proves the finite reverse bound. The exact model is in [CROWN §1](CROWN.md). In particular the proof below needs no effectiveness assumption about an ultrafilter and uses no black-box form of a group-stability theorem.

## 2. The two smoothing maps

Let
\[
 H=(a,b,c,d_1,e_0),\qquad G=(a,b,c,d_1,e_0,r,t,u,v),\qquad
 \kappa=2^{-20},\quad K=\kappa^{-1/2}=1024,\quad\beta=2^{-4550}.
\]
For each \(U=H,G\) we construct a convex combination \(\Phi\) of unitary conjugations satisfying, for every contraction \(x\),
\[
    \|x-\Phi x\|_2\le K\sqrt{E_U(x)}+\beta,\qquad
                  \sqrt{E_U(\Phi x)}\le\beta .                      \tag{3}
\]

### Cyclic averages

For \(h_i\) the five entries of \(H\), let \(A_i\) average \(\pi_{h_i}^n\) over \(-9\le n\le9\), \(Q_i=I-A_i,\ D=\sum Q_i\). These are selfadjoint and \(0\le D\le10I\). For \(S_H=\sum_{h\in H} d_h(x)^2\), the energy of one average is half the average squared displacement. The sum of the squares of the exponents is 570. Thus
\[
          S_H/38\le b_D(x):=\langle Dx,x\rangle\le15 S_H.
\]
On contractions I claim
\[
 \|Lx\|_2^2\ge b_L(x)/16-\nu,\qquad
 b_L(x)=\langle Lx,x\rangle,\quad \nu=2^{80}\delta,                  \tag{4}
\]
for \(L=D\) and for the shear operator below.

For a pair \(X,Y\) of distinct positions of \(H\), write \(C=[X,Y]\). Then \(X^{19},Y^{19},[C,X],[C,Y]\) are within \(2^9\delta\) of 1. The order law is by conjugation. Conjugation by \(y\) sends \(a,b,c\) to \(b,c,a\), with error at most \(\delta\) on the last. Either one or two rotations of the given centralities realizes each pair in this triple, at cost at most \(1+2\cdot10\) in units of \(\delta\). Conjugation by \(r\) fixes \(a,b\) within \(\delta\) and cycles \(c,d_1,e_0\) within \(2\delta\) by \(r^3\). One can use \(r\) or \(r^{-1}\) to reach either new position. This gives the other mixed pairs, and rotation of \([c,d_1]\) gives the last three commuting pairs. For an almost commuting pair either centrality costs at most twice the commutator error. Swapping \(X,Y\) inverts the commutator. All of these estimates fit \(2^9\delta\). Also \(C^{19}\) is within \(2^{18}\delta\) of 1. In \(X^{19}Y\) move \(Y\) to the left by \(XY=CYX\), moving the new \(C\)'s to the front at cost at most \(171\) centralities, then use the order law twice.

Use the group of triples modulo 19 with
\((i,j,k)(i',j',k')=(i+i',j+j',k+k'-i'j)\). Associativity follows by bilinearity, the identity is zero and the inverse is \((-i,-j,-k-ij)\). Set \(\sigma(i,j,k)=X^iY^j C^k\) with representatives 0 through 18. Then
\[
                  \|\sigma(g)\sigma(h)-\sigma(gh)\|_2\le2^{40}\delta.
\]
Indeed there are at most \(18^2\) crossings of \(Y\) and \(X\), each replaced by \(C^{-1}XY\). Park the new central letters at the right. Fewer than \(500^2\) central moves and 500 reductions of powers suffice, each costing at most \(2^{18}\delta\).

Embed the matrix Hilbert space isometrically into functions on these triples, with uniform measure, by \(Jx(g)=\pi_{\sigma(g)}x\). Right translation by any element agrees on \(Jx\) with \(J\pi_{\sigma(h)}x\) within \(2^{41}\delta\) for contractive \(x\). Replacing residues by signed exponents in the averages costs less than another \(2^{41}\delta\). In the exact regular representation the two averages are projections. On the trivial central character they commute. Otherwise write \(XY=\zeta YX\) for a primitive 19th root \(\zeta\) in that representation. The translates \(Y^j v\) of an \(X\)-fixed vector are mutually orthogonal for \(0\le j<19\) by their \(X\)-eigenvalues. Thus the two invariant spaces have angle cosine at most \(1/\sqrt{19}\) there. The proof of [KAZHDAN §1](KAZHDAN.md) gives
\((Q_i+Q_j)^2\ge(1-1/\sqrt{19})(Q_i+Q_j)\) in that representation. Transporting back gives the quadratic inequality with additive error \(2^{48}\delta\), and \(|\|Q_i x\|_2^2-b_{Q_i}(x)|\le2^{48}\delta\). Indeed the errors in the vectors are at most \(2^{43}\delta\) and their norms at most 4. Sum the ten pair bounds and subtract three copies of each single squared norm. The coefficient of \(b_D\) is \(1-4/\sqrt{19}>1/16\), proving (4).

### Shears and propagation

In order \(12,13,21,23,31,32\), use \(t,p,q,u,v,[v,t]\). Let \(L=D'=12I-\sum \pi_s\) over these six entries and their inverses. Then \(0\le D'\le24I\), \(S_T\le b_{D'}(x)\le17 S_T\) for \(S_T=d_t(x)^2+d_u(x)^2+d_v(x)^2\). Each commutator contributes at most eight times the sum of the two input squares and each input occurs twice.

The order law of \(r\) cycles the three basic shear letters and their three commutators to accuracies \(2\delta,8\delta\) respectively, also in the inverse direction. Rotating \([t,u]=p\) and \([q,p]=u\) gives the six root identities. The centralities of \(p\) with \(t,u\) and their rotations supply the six same-row or same-column pairs. Substitution in a word of at most five shear entries gives unsigned errors below \(2^9\delta\). From \(AB\simeq CBA\), inversion of one input costs at most one additional interchange with \(C\), by multiplying on opposite sides by the same inverse. Inverting both costs at most two more centralities in total. Hence all signed laws have error below \(2^{12}\delta\). The error bound of [KAZHDAN §2](KAZHDAN.md) proves (4) with room to spare.

For \(g=r,t,u,v\) and \(h\in H\), \(ghg^*\) is within \(2^{12}\delta\) of an \(H\)-word of length at most 16. For \(t\) this is exactly the four fixed points and the movement equation. For \(u,v\) first rotate the input, apply the equation, rotate its output, paying at most \(2\delta\) per rotated letter. For \(r\) the bound was already checked. For \(g\) itself in \(H\) the same statement holds by a word of length three, with zero error.

### Iteration

For \(L=D,D'\) put \(J_L=I-L/32\). This is a selfadjoint convex average of conjugations. Since \(0\le L\le24I\),
\[
 b_L(J_Lx)\le b_L(x)-\|Lx\|_2^2/32
       \le (1-1/512)b_L(x)+\nu/32.
\]
When \(b=b_L(x)\ge32\nu\), (4) gives \(\|Lx\|_2^2\ge b/32\). Therefore
\[
 \|x-J_L x\|_2=\|Lx\|_2/32
 \le 2\sqrt{32}\,(\sqrt b-\sqrt{b_L(J_Lx)}).
\]
When \(b<32\nu\), the left side is at most \(\sqrt{24\cdot32\nu}/32<\sqrt\nu\). Summing for \(m=2^{26}\) steps and writing \(F_L=J_L^m\),
\[
 b_L(F_Lx)\le24e^{-m/512}+16\nu\le2^{-18880},
 \qquad\|F_Lx-x\|_2\le12\sqrt{b_L(x)}+m\sqrt\nu.
\]
Here \(m\sqrt\nu=2^{-9434}\). In particular \(\Phi=F_D\) suffices for \(H\).

For \(G\) use \(w=(I+\pi_r+\pi_r^2)F_{D'}x/3\), \(p_0=F_D w=\Phi x\). By the order and rotation estimates, \(d_g(w)\le s=2^{-9200}\) for \(g=r,t,u,v\). Each \(h\in H\) has \(d_h(p_0)\le s\). The distance inequality in (3) follows from
\[
 \|p_0-x\|_2\le\|F_D x-x\|_2+\|F_{D'}x-x\|_2+d_r(x),\qquad
         6(12(\sqrt{15}+\sqrt{17})+1)<1024.
\]
For \(g=r,t,u,v\) write \(p'=\pi_g^{-1}p_0\). By propagation, \(d_h(p')\le16s+2^{13}\delta\le17s\) for all \(h\in H\). Thus \(F_D\) moves each of \(p_0,p'\) by at most \(2^{12}s\), using \(12\sqrt{15\cdot5}\cdot17s+m\sqrt\nu\). Self-adjointness gives
\[
 \|p_0-p'\|_2^2=2\operatorname{Re}\langle w,F_D(p_0-p')\rangle
 \le2(2^{13}s+|\langle w-\pi_g w,p_0\rangle|)\le2^{15}s\le\beta^2.
\]
This proves (3) also for \(G\).

## 3. Selecting projections

For one tuple \(U\) and its map (3) set
\[
 \alpha=2^{-3000},\quad \gamma=2^{-140},\quad\lambda=\gamma^2,\quad
 \eta=2^{-350}.
\]
The paragraphs through the stack cutoff reuse the draft with these scales and the estimates specified here. The trace allowance in (7) uses
\(\kappa\beta^2/\alpha+36\beta^2/\alpha^2\le\alpha\).
The last inequality in (10) follows from \(2^{18}\kappa^{-2}\sqrt{54\alpha}<2^{-1438}\).

Use (3) for one fixed tuple \(U=(u_j)\). Write \(E=E_U\). Here and in §4, even on maps between different Hilbert spaces the squared norm is \(\mathrm{Tr}(X^*X)/d\) with the **original** \(d\). Write \(1_I(B)\) for the spectral projection of a Hermitian matrix.

We use three spectral estimates (ALT 413–553). For Hermitian \(x\) in an eigenbasis with eigenvalues \(x_i\),
\[
 E(x)=\sum c_{ij}|x_i-x_j|^2,\qquad
 c_{ij}=\frac1{4hd}\sum_\ell |(u_\ell)_{ij}|^2.
\]
Both marginals of \(c\) are \(1/(4d)\). Integrating threshold energies over any interval gives at most \(\sqrt{E(x)}/2\), by replacing squared indicator differences by interval lengths and applying Cauchy–Schwarz. For positive contractions \(x_k\) of total trace \(b\) and thresholds in \([l,L]\subset(0,1]\), the integral of the **sum** is at most \(\sqrt{b\sum E(x_k)/(2l)}\). Indeed contributing pairs have at least one eigenvalue \(\ge l\), so their total weight is at most \(b/(2l)\). Finally for \(x\ge0\), without an upper bound,
\[
 \int_0^\infty E(1_{[t,\infty)}(x^2))\,dt
 \le\sqrt{\tau(x^2) E(x)}.                                         \tag{6}
\]
Use \(|x_i^2-x_j^2|=|x_i-x_j|(x_i+x_j)\) and the marginal sums. Thresholds may be chosen off the finitely many eigenvalues. We also use Hilbert–Schmidt Lipschitz functional calculus, obtained by comparing entries in the two eigenbases. Applying absolute value to the selfadjoint dilation of a rectangular matrix gives \(\||X|-|Y|\|_2^2\le2\|X-Y\|_2^2\). An odd Lipschitz function acting on singular values preserves its Lipschitz constant by the same dilation, since both off-diagonal blocks contribute equally.

### Repair (ALT 563–795)

There is a projection \(r_0\) with \(\tau(1-r_0)\le\alpha\) such that every projection \(p\le r_0\) with \(E(p)\le\kappa\tau(p)/64\) admits a projection \(f\) with
\[
 \|f-p\|_2^2\le36 E(p)/\kappa,\quad E(f)\le\alpha\tau(p),\quad
 \tau(p)/3\le\tau(f)\le5\tau(p)/3.                                  \tag{7}
\]

To prove this discard the supports of two maximal orthogonal families of bad nonzero projections, chosen separately. For the first, \(E(p)\ge\alpha\tau(p)\) and \(\|p-\Phi p\|_2>2\kappa^{-1/2}\sqrt{E(p)}\). For the second, \(E(\Phi p)>\alpha^2\tau(p)/36\). Apply (3) to random independent sign sums of an orthogonal family, which are contractions. The squared norms of the images under each linear map add in expectation. For the first family the root sum of squared distances is thus at most \(\kappa^{-1/2}\sqrt{\sum E(p)}+\beta\), by the triangle inequality in mean square. Hence \(\sum E(p)\le\kappa\beta^2\). For the second, \(\sum E(\Phi p)\le\beta^2\). The trace of the join discarded is at most \(\kappa\beta^2/\alpha+36\beta^2/\alpha^2\le\alpha\).

On the remainder take \(f=p\) if \(E(p)<\alpha\tau(p)\) or \(p=0\). Otherwise \(z=\Phi p\) is a positive contraction of trace \(\tau(p)\), with \(\|z-p\|_2^2\le4 E(p)/\kappa\) and \(E(z)\le\alpha^2\tau(p)/36\). Cut \(z\) at a threshold in \([1/3,2/3]\). The family estimate gives a cut of energy \(\le\alpha\tau(p)\). Every such cut has squared distance from \(p\) at most \(9\|z-p\|_2^2\) by comparing 0 and 1 to each eigenvalue, weighted by the diagonal entries of \(p\) and \(1-p\) in an eigenbasis of \(z\). The squared distance of projections bounds their trace difference in absolute value. Since \(36/64=9/16\), this proves (7).

### Minimum-rank choices (ALT 1658–1743)

Start with \(S_0=1-r_0\). At step \(i\) let
\[
 b_i=1_{[0,\kappa/512]}(S_{i-1}),\qquad
 w_i=\operatorname{polar}(r_0 b_i).
\]
Since \(S_{i-1}\ge1-r_0\), \(w_i\) is an isometry from \(b_i\) into \(r_0\). For projections \(p\le b_i\),
\[
 \|w_i p w_i^*-p\|_2^2\le(\kappa/256)\tau(p),\qquad
 E(w_i p w_i^*)\le2E(p)+(\kappa/128)\tau(p).                         \tag{8}
\]
Indeed \(b_i w_i b_i=(b_i r_0 b_i)^{1/2}\ge\sqrt{1-\kappa/512}\,b_i\). Compress again by \(p\) to bound \(\tau(pw_i p w_i^*)\). The energy bound uses \(\sqrt E\le\|\cdot\|_2\).

Take a **minimum-rank** nonzero \(p_i\le w_i w_i^*\) with \(E(p_i)<\kappa\tau(p_i)/64\), stopping when there is none. Use (7) to find \(f_i\), put \(S_i=S_{i-1}+f_i\). Then \(\|f_i-w_i^*p_i w_i\|_2\le(3/4+1/16)\sqrt{\tau(p_i)}\) by (7) and (8), so \(\tau(b_i f_i)\ge\tau(f_i)/2\). To count the total mass, put \(D_i=(1+4S_{i-1})^{-1}\). The increase in \(\tau(1-(1+4S)^{-1})\) is
\[
 4\tau\big(D_i f_i(1+4 f_iD_i f_i)^{-1}f_iD_i\big)
 \ge\tfrac45\tau(f_iD_i^2)\ge\tfrac38\tau(f_i),
\]
since \(D_i^2\ge (1+\kappa/128)^{-2}b_i\). This forces termination after at most \(8d\) steps, owing to (7), and gives
\[
 \sum_i\tau(p_i)\le8,\quad \sum_i\tau(f_i)\le8/3,\quad
 E(1-r_0)+\sum_i E(f_i)\le 9\alpha.                                 \tag{9}
\]

For the final sum \(S_m\), stack \(1-r_0,f_1,\ldots,f_m\) as a column. Its absolute value is \(\sqrt{S_m}\). Comparing it with its conjugate by \(u_j\) on the right and copies of \(u_j\) on the left, the rectangular absolute-value inequality gives \(E(\sqrt{S_m})\le18\alpha\). By (6) some low spectral projection \(q=1_{[0,\theta]}(S_m)\), \(\theta\in[\kappa/1024,\kappa/512]\), has \(E(q)\le (1024/\kappa)\sqrt{54\alpha}\). Stopping and (8) give \(E(q)\ge\kappa\tau(q)/256\). Therefore
\[
                   \tau(1_{[0,\gamma]}(S_m))\le 2^{18}\kappa^{-2}\sqrt{54\alpha}
                   \le\gamma.                                    \tag{10}
\]
The same use of minimality at step \(i\) shows \(E(q)\ge\kappa\tau(q)/256\) for every \(q\le b_i\) of rank strictly less than that of \(p_i\).

## 4. Overlapping subspaces and a map into the direct sum

### Resolvents and covariance (ALT 830–1131)

For any list of projections starting with zero running sum and any unitary \(u\) use the following finite inequality. Write \(A_i\) for the sum **before** inserting projection \(f_i\), \(R_i=(\lambda+A_i)^{-1}\), \(0<\lambda\le1\). Then
\[
     \sum_i\|[u,R_i] f_i\|_2^2\le148\lambda^{-3}\sum_i\|[u,f_i]\|_2^2 . \tag{11}
\]
Here and below brackets with matrices in norm estimates denote additive commutators. For clarity, the proof of the constant is as follows. First take \(u=u^*\). During insertion let \(A=\lambda+A_i+t f_i\), \(B=uAu,\ R=A^{-1},\ K=R-B^{-1}\), \(\epsilon_i=\|[u,f_i]\|_2\), \(z_i(t)=\|[u,R]f_i\|_2\), \(0\le t\le1\). The potential \(\tau(AB^{-1})-1\) equals \(\tfrac12\|A^{-1/2}[u,A]A^{-1/2}\|_2^2\), initially zero. Differentiating gives
\[
 \tau(f_i B^{-1}-f_i R B R)
   =-\operatorname{Re}\tau([u,f_i]^*[u,R])-\|B^{1/2}K f_i\|_2^2
   \le\lambda^{-1}\epsilon_i^2-\tfrac\lambda2 z_i(t)^2 .
\]
Indeed \(RBR=B^{-1}+2K+KBK\). Only the two off-diagonal blocks relative to \(f_i\) contribute to the first term, so its absolute value is at most \(\sqrt2\epsilon_i z_i(t)\). Thus \(\sum_i\int_0^1 z_i(t)^2\,dt\le2\lambda^{-2}\sum_i\epsilon_i^2\). Taking commutators in \(R_i=R+tR_i f_i R\), then multiplying on the right by \(f_i\), gives
\[
 z_i(0)\le(1+t/\lambda)z_i(t)+(t/\lambda)z_i(0)+(t/\lambda^2)\epsilon_i.
\]
For \(0\le t\le\lambda/2\) this yields \(z_i(0)\le3z_i(t)+\lambda^{-1}\epsilon_i\). Square, average and sum to get constant \(72+2=74\). For general \(u\) use the symmetry with off-diagonal blocks \(u,u^*\) and doubled projections. The two right-hand energies agree, and keeping only the \(u\) half on the left costs a factor two, proving (11).

Now prepend \(1-r_0\) to the list of §3. Use \(\lambda=\gamma^2,\ R_i=(\lambda+S_{i-1})^{-1}\) at each subsequent step and put
\[
 H_i=1+f_i R_i f_i,\quad X_i=\sqrt\lambda R_i f_i H_i^{-1/2},\qquad
 D_i=X_i X_i^*=\lambda(R_i-R_{i+1}).
\]
The last equality is the inverse update formula. This new \(D_i\) is a contraction, \(\sum D_i\le1\), \(\operatorname{rank}D_i\le\operatorname{rank}f_i\), and \(\sum\tau(S_{i-1}^2 D_i)\le3\lambda\) by \(D_i\le\lambda R_i f_i R_i\). With \(z_i=\|[u,R_i]f_i\|_2\) we have
\[
 \|[u,H_i^{-1/2}]\|_2\le\lambda^{-1}\epsilon_i+z_i/2,\qquad
 \|[u,X_i]\|_2\le 2\lambda^{-3/2}\epsilon_i+2\lambda^{-1/2}z_i.
\]
The first follows from the \(1/2\)-Lipschitz bound above 1 and expansion of the commutator. The second follows by the product rule. The commutator with \(D_i\) costs at most twice the latter, since \(\|X_i\|_\infty\le1\). Hence (9), (11) give
\[
       \sum E(D_i)\le 2^{14}\lambda^{-4}\,9\alpha\le 2^{-1862}.
\]
Apply the family threshold estimate of §3 with \([\gamma,2\gamma]\), obtaining projections \(q_i\) of rank at most \(\operatorname{rank}f_i\) with
\[
 \sum E(q_i)\le2^{-721}\le\eta^2,\qquad
 \sum\tau(S_{i-1}^2q_i)\le3\gamma,\qquad
 \tau\left(\left(1-\sum q_i\right)_+\right)\le9\gamma.               \tag{12}
\]
The first bound uses $(2^{-1862}/(2\gamma^3))^{1/2}=2^{-721.5}$. The middle bound uses \(q_i\le D_i/\gamma\). For the last one, \(\tau((D_i-q_i)_+)\le2\gamma\tau(f_i)\). Also
\(\tau(1-\sum D_i)\le\tau(1-r_0)+\tau(\lambda R_{m+1})\le\alpha+2\gamma\)
by (10) and \(\lambda/(\lambda+x)\le1_{[0,\gamma]}(x)+\gamma\). Use trace subadditivity of the positive part, immediate by maximizing against effects.

### A cutoff for the stacked map

Let \(V\) be the original \(d\)-space, \(\mathscr K=\bigoplus_i q_iV\), \(\dim \mathscr K\le3d\), and \(T:V\to \mathscr K,\ x\mapsto(q_i x)_i\). Let \(v_j\) act in each summand by a polar unitary of \(q_i u_j q_i\). Put
\[
 \mathcal I(Y)=(4h)^{-1}\sum_j\|v_jY-Yu_j\|_2^2 .
\]
The singular-value bound \((1-x)^2\le1-x^2\) on \([0,1]\) gives \(\mathcal I(T)\le\sum E(q_i)\). Indeed in each summand the squared edit on \(q_i\) is at most the squared leakage out of \(q_i\), and the error on \(1-q_i\) is the leakage into \(q_i\). Thus \(E(|T|)\le2\eta^2\) by rectangular absolute value. Cut \(|T|\) at some threshold in \([1/2,3/4]\) to obtain \(p\) with \(E(p)\le3\eta\) by §3. Since \(T^*T=\sum q_i\), (12) implies \(\tau(1-p)\le(16/7)9\gamma<21\gamma\).

Replace each singular value \(x\) of \(T\) by \(\min(1,2x)\), obtaining \(C\). It is a contraction and \(\mathcal I(C)\le4\mathcal I(T)\) by odd Lipschitz calculus. Then \(Y=Cp\) is a partial isometry with initial projection \(p\) and
\[
                  \mathcal I(Y)\le 2\mathcal I(C)+2E(p)\le8\eta.
\]

## 5. Expansion and smoothing on the larger space

We keep the whole \(\mathscr K\), including the overlaps. Write \(J_i:q_iV\to V\) for inclusion, \(v_{ji}\) for the coordinate of \(v_j\). From \(q_i\le D_i/\gamma\) we get the two **operator** bounds
\[
 \sum q_i\le\gamma^{-1}I,\qquad
         q_i(1-b_i)q_i\le(512/\kappa)^2(\lambda/\gamma)q_i=2^{-82}q_i. \tag{13}
\]
Indeed \(S_{i-1}D_i S_{i-1}\le\lambda I\) since \(S_{i-1}R_i\) is a contraction. It follows that \(\|S_{i-1}q_i\|_\infty^2\le\lambda/\gamma\). Use \(1-b_i\le(512/\kappa)^2 S_{i-1}^2\). The second bound in (13) is essential. It gives a loss proportional to the **particular subprojection** being tested.

Put \(D_{ji}^{\pm}=u_j^{\pm1}J_i-J_i v_{ji}^{\pm1}\) and
\[
  \xi_i=(2h)^{-1}\sum_{j,\pm}\|D_{ji}^{\pm}\|_2^2,\quad
  \xi=\sum_i\xi_i\le4\eta^2 .
\]
The two signs have equal norm by multiplication by unitaries, and \(D_{ji}^{-}\) is the adjoint of the \(i\)-component of \(Tu_j-v_jT\). This proves the bound from \(\mathcal I(T)\).

### Expansion before and after pruning

If \(Q\) is a projection in one summand of rank at most half that summand's dimension, set \(y=J_i Q J_i^*,\ l=\tau((1-b_i)y)\). By (13), \(l\le 2^{-82}\tau(y)\). Put \(x=b_i y b_i,\ \widehat y=1_{[1/2,1]}(x)\). Then
\[
 \operatorname{rank}\widehat y\le\operatorname{rank}Q
 \le\tfrac12\operatorname{rank}f_i <\operatorname{rank}p_i,\quad
 \|y-\widehat y\|_2^2\le 2l,\quad \tau(\widehat y)\ge\tau(y)-2l.
\]
For the middle inequality use \(2x+\widehat y-2x\widehat y\le\operatorname{supp}x\) by scalar comparison, \(\tau(y\widehat y)=\tau(x\widehat y)\) and \(\operatorname{rank}x\le\operatorname{rank}y\). By minimum rank at step \(i\) (§3) and the seminorm bound,
\[
 E_U(y)\ge E_U(\widehat y)/2-2l
      \ge(\kappa/512)\tau(y)-3l\ge(\kappa/1024)\tau(y).
\]
Expand the additive commutator with \(u_j\) as
\[
    J_i(v_{ji}Q-Qv_{ji})J_i^* +D_{ji}^+ QJ_i^*-J_i Q(D_{ji}^-)^* .
\]
Use \((a+b+c)^2\le2a^2+4b^2+4c^2\), sum and divide. This gives
\[
              E_v(Q)\ge k\tau(Q)-\xi_i,\qquad k=2^{-31}.          \tag{14}
\]

Here are details of the pruning step (compare ALT 1531–1636). Discard an entire summand with identity \(P\) if \(\xi_i>k\tau(P)/16\). In a remaining nonzero summand start with \(Q=P\). Remove a nonzero projection \(s\le Q\) of at most half its rank if
\[
        (4h)^{-1}\sum_j\|Qv_jQ s-sQv_jQ\|_2^2 <(k/16)\tau(s),
\]
then replace \(Q\) by \(Q-s\) and repeat until impossible. For a sum \(L\) of the first removals, \(E_v(L)=E_v(P-L)\le(k/16)\tau(L)\). Indeed entries between a removed piece and the final remainder, in both directions, are counted in that piece's removal inequality. At a first crossing of \(\tau(P)/4\), the upper bound on the last removal would give \(\tau(L)<5\tau(P)/8\). Applying (14) to the smaller side gives energy at least \(3k\tau(P)/16\), a contradiction. Thus \(\tau(L)\le2\xi_i/k\) by (14) and \(E_v(P-L)\le\xi_i/8\).

Denote the retained subblocks by \(e_i\) and write \(e_0=I_{\mathscr K}-\sum e_i\). Then \(\tau(e_0)\le16\xi/k\le2^{37}\eta^2\). In every retained block write \(e_i v_j e_i=b=V_b |b|\) with a unitary polar completion. Take the two unitaries
\[
                   V_b(|b|\pm i\sqrt{e_i-|b|^2}).
\]
Their average is \(b\). Assemble the corresponding two choices \(w_j^\pm\) over all blocks, taking identity on \(e_0\) and splitting \(e_0\) into rank-one blocks. Denote this doubled tuple by \(W\). It has edit
\[
  D_*^2=(2h)^{-1}\sum_{j,\pm}\|w_j^\pm-v_j\|_2^2
                  \le \xi+4\tau(e_0)\le 2^{42}\eta^2.              \tag{15}
\]
For each sign and \(j\), the squared edit is at most twice the squared off-block part (relative to the retained blocks and the **unsplit** \(e_0\)) plus \(4\tau(e_0)\). Inside a retained block the squared edit equals its leakage. The mean squared off-block part is \(2\sum E_v(e_i)+2E_v(e_0)=4\sum E_v(e_i)\) since distinct retained blocks come from distinct original summands.

On each block at-most-half-rank projections have \(W\)-energy at least \((k/16)\tau(Q)\) by convexity and termination. This gives scalar gap \((k/16)^2=2^{-70}\) for \(E_W\). Indeed for a positive \(B\) supported on at most half a block, integrate over the spectral projections of \(B^2\) and use (6) to obtain \((k/16)\|B\|_2^2\le\|B\|_2\sqrt{E_W(B)}\). For a Hermitian matrix subtract a median eigenvalue. Its two parts have support of at most half rank each, and their energies sum to at most the original by scalar comparison on pairs of eigenvalues. The scalar mean is a best scalar approximation. Real and imaginary Hermitian parts give the complex case since both squared norms and energies add. Rank-one blocks satisfy the conclusion automatically.

### Transferring (3) without a loss in the number of summands

Use the original coordinates \(q_iV\) in this paragraph. For a contraction \(X\) of \(\mathscr K\) write
\[
       B_{ij}=J_i X_{ij}J_j^*,\quad Z_{ij}=\Phi(B_{ij}),\quad
                    (\Psi X)_{ij}=J_i^* Z_{ij}J_j .
\]
The block operator \(B=(B_{ij})\) on copies of \(V\) is contractive by the isometric embedding \(\bigoplus J_i\). So is \(Z=(Z_{ij})\), since the **same** convex combination of conjugations is applied on all rectangles. In particular \(\Psi X\) is contractive.

Take two independent lists of independent uniform signs \(\epsilon_i,\delta_j\). By (13), \(\|\sum_{ij}\epsilon_i\delta_j B_{ij}\|_\infty\le1/\gamma\). Indeed this sum equals \(L_\epsilon X L_\delta^*\), where \(L_\epsilon\) is the row of signed inclusions with \(L_\epsilon L_\epsilon^*=\sum q_i\). Apply (3) after multiplying by \(\gamma\), then divide and take root mean squares. Pairwise orthogonality of the products of signs gives
\[
 \left(\sum_{ij}\|B_{ij}-Z_{ij}\|_2^2\right)^{1/2}
 \le K\left(\sum_{ij}E_U(B_{ij})\right)^{1/2}+\beta/\gamma,\qquad
 \left(\sum_{ij} E_U(Z_{ij})\right)^{1/2}\le\beta/\gamma.
\]
The first left side dominates \(\|X-\Psi X\|_2\). The first right energy root is bounded by \(\sqrt{E_v(X)}+2\eta\), and \(\sqrt{E_v(\Psi X)}\) is bounded by the second left side plus \(2\eta\). To see both claims write \(\mathcal J=\bigoplus J_i\). The commutator of \(\mathcal J X\mathcal J^*\) with \(\bigoplus u_j\) differs from the embedded commutator with \(v_j\) by two terms involving \(\bigoplus_i D_{ji}^\pm\) and contractions. Each contributes at most \(\eta\) to the root mean square with divisor \(4h\). The same expansion applies to \(\mathcal J^* Z\mathcal J\) since \(Z\) is a contraction. Here \(j\) in \(u_j\) denotes a generator, independently of the column index.

On contractions, changing from \(v\) to \(W\) changes the root energy by at most \(D_*\). Since \(\beta/\gamma+K(2\eta+D_*)\le b_*=2^{-316}\), we have proved
\[
    \|X-\Psi X\|_2\le K\sqrt{E_W(X)}+b_*,
       \qquad \sqrt{E_W(\Psi X)}\le b_* .                          \tag{16}
\]
We do not require \(\Psi\) to preserve trace or be unital. This transfer is the reason to retain the operator bound on the sum of the \(q_i\)'s.

Write \(\mathcal I_W\) for the corresponding intertwining error between \(W\) and the repeated original tuple, with divisor \(8h\). The cutoff of §4 satisfies
\[
       \sqrt{\mathcal I_W(Y)}\le\sqrt{8\eta}+D_*\le2^{-172}.        \tag{17}
\]
The inverse actions give the same error by multiplying on each side by a unitary.

## 6. Reconstruction in the direct sum

This part adapts ALT 1922–2385. In addition to (16) we use the **exact** invariant partition for \(W\), indexing the retained blocks and the rank-one blocks together. In this section sizes \(m_i\) are ordinary ranks and \(\|\cdot\|_{\rm F}\) is the unnormalized Frobenius norm. Use
\[
  T=\tfrac12 I+\tfrac1{4|W|}\sum_{w\in W}(\pi_w+\pi_{w^*}),
  \quad N=2^{82},\quad F=T^N,\quad \rho=2^{-248}.
\]
The lazy average \(T\) is a positive selfadjoint contraction on the Hilbert space of matrices, \(E_W\) is the form of \(I-T\), and \(T,F\) are convex combinations of unitary conjugations preserving every block rectangle. The form \(E_F(X)=\langle (I-F)X,X\rangle\), in either normalization used consistently, satisfies
\[
 E_W(X)\le E_F(X)\le N E_W(X),\qquad \|(I-F)X\|_2\le\sqrt{E_F(X)}.
\]
The root of this form is subadditive on products of contractions by the product rule for commutators, since it is a root mean square displacement with a factor \(1/\sqrt2\). The scalar gap shows that on each diagonal block \(F\) is within \(\sigma=(1-2^{-70})^N\le e^{-4096}\le\rho\) in \(2\to2\) norm of scalar averaging.

### The intermediate interval

For a rectangle \(ij\) let \(M=\max(m_i,m_j),\ l=\min(m_i,m_j)\). If \(F v=\mu v\) there, normalize by \(\|v\|_{\rm F}^2=M\). Then
\[
       (\mu^2-\sigma)\operatorname{Tr}|v|^4\le M,\qquad
                      \mu^2-\sigma\le l/M.                         \tag{18}
\]
Indeed \(F(v)^*F(v)\le F(v^*v)\) by convexity. Multiply by \(v^*v\) under trace when \(m_j=M\), using the diagonal estimate on that rectangle. If \(m_i=M\), apply this to \(v^*\). Cauchy–Schwarz gives \(\operatorname{Tr}|v|^4\ge M^2/l\).

Join distinct indices by an edge if their rectangle has some eigenvalue \(1/2\le\mu<1-\rho\). Symmetry follows by adjoints. No diagonal contains such an eigenvalue. Choose a maximal matching, one orientation per matched edge and one such \(v\) on each. Set \(m=\sum_{\rm matching} M/d\). Form \(X\) by clipping each of these \(v\)'s at singular value 8 and dividing by 8, summing the resulting matrices in the indicated rectangles. This is a contraction, by disjointness. In each rectangle \(\operatorname{Tr}|v|^4\le 8M\) by (18), so clipping before division moves \(v\) by at most \(\sqrt{M/8}\) in Frobenius norm. Projection of \(X\) onto the sum of the selected lines has 2-norm at least \(\sqrt m/16\).

The \(T\)-eigenvalue of each \(v\) is \(\mu^{1/N}\) because \(T\) is positive and \(F=T^N\). Thus \(1-\mu^{1/N}\le(\log 2)/N\le1/N\). Clipping does not increase any of the commutators in Frobenius norm, by the odd Lipschitz calculus applied to the two unitary actions on the rectangle. Hence \(\sqrt{E_W(X)}\le\sqrt m/(8\sqrt N)\). Apply (16). On the selected lines the form \(E_F\) is at least \(\rho\) times the squared norm. Using the energy bound for \(\Psi X\) yields
\[
 \sqrt m/16\le K\sqrt m/(8\sqrt N)+b_*+\sqrt{N/\rho}\, b_*,
 \quad m\le 2^{12} N b_*^2/\rho=2^{-290}.                        \tag{19}
\]
This test is why an idempotence bound for \(F\) on arbitrary contractions is unnecessary. Discard the endpoints of this matching. The discarded trace is at most \(2m\). On every remaining rectangle the spectrum is in \([0,1/2)\cup[1-\rho,1]\).

### The high lines

Call a remaining pair related if its rectangle has a high eigenvalue \(\mu\ge1-\rho\). For its normalized eigenvector \(v\) and a polar partial isometry \(u\) completed to rank \(l\), (18) gives
\[
 l\ge(1-3\rho)M,\qquad
 \operatorname{Tr}|v|^4\le(1+4\rho)M,\qquad
 \|u-v\|_{\rm F}\le2\sqrt{\rho M}.
\]
The last follows by \((x-1)^2\le(x^2-1)^2\) on the singular values, padded by zeros to length \(M\). Thus the root of the unnormalized \(E_F\) on \(u\) or \(u^*\) is at most \(3\sqrt{\rho M}\).

* If there are two orthogonal high eigenvectors, their polar completions \(u,z\) satisfy \(|\operatorname{Tr}u^*z|\le4\sqrt\rho M\). Yet \(\|u^*z\|_{\rm F}^2\ge2l-m_i\ge(1-6\rho)M\) by the trace overlap inequality for two projections. By the product rule, \(\|(I-F)u^*z\|_{\rm F}\le6\sqrt{\rho M}\). The diagonal scalar gap for \(F\) puts this product within \(7\sqrt{\rho M}\) of its scalar part, which has norm at most \(5\sqrt{\rho M}\), a contradiction.
* If \(i\sim j\) and \(j\sim k\), all three sizes are at least \((1-6\rho)M_0\), where \(M_0\) is their maximum. The product of the corresponding polar completions has squared Frobenius norm at least \((1-12\rho)M_0\) by the same projection inequality. Its displacement by \(F\) is at most \(6\sqrt{\rho M_0}\). Without a high eigenvalue the displacement would be at least half its norm, a contradiction. Reflexivity and symmetry use the fixed block units and adjoints.

In each equivalence class choose a smallest block \(o\) of size \(l_0\). From \(io\) take a polar completion \(U_i:o\to i\), an isometry, with identity at \(o\). The \(W_{ij}=U_iU_j^*\) are matrix units in the class. The root of their unnormalized \(E_F\) is at most \(7\sqrt{\rho l_0}\) by the product bound. Thus \(W_{ij}/\sqrt{l_0}\) is within \(14\sqrt\rho\) of the unique high line, using \(1/2\) for the displacement on its orthogonal complement. The corresponding orthogonal line projections differ in operator norm by at most \(14\sqrt\rho\), as is seen on the two-dimensional span. This argument includes the diagonal.

Let \(P_0\) be the sum of the retained block units and \(Q_0=\sum U_iU_i^*\). The matrix units span an algebra on \(Q_0\). Add the full algebra on \(1-Q_0\) to make a unital algebra \(\mathcal D\) on \(\mathscr K\). We have
\[
        \tau(1-P_0)\le2^{-289},\qquad \tau(P_0-Q_0)\le9\rho,
\]
since the dimension of \(\mathscr K\) is at most \(3d\). For any contraction \(Z\), its distance to the span of the units is at most
\[
 \sqrt{2\tau(1-P_0)}+\sqrt{2 E_F(Z)}+14\sqrt{3\rho}.
\]
First cut \(Z\) down to \(P_0\). Its component on the low spectral subspace of those rectangles has squared norm at most \(2E_F(Z)\). Then replace the high line projections by the unit projections using orthogonality of rectangles, so no count of blocks is incurred. Conversely the root of \(E_F\) on any contraction of \(\mathcal D\) is at most \(7\sqrt{3\rho}+\sqrt{\tau(1-Q_0)}\). This follows by adding squares on the unit rectangles, and bounding the extra corner by its 2-norm. Apply the first estimate to \(Z=\Psi X\), combine with (16) and \(E_F\le N E_W\), and use \(E_W\le E_F\) in the converse. Thus, writing \(E_{\mathcal D}\) for the trace expectation,
\[
 \begin{split}
 \|X-E_{\mathcal D}X\|_2&\le K\sqrt{E_W(X)}+2^{-116} &&(\|X\|_\infty\le1),\\
 \sqrt{E_W(Z)}&\le2^{-116} &&(Z\in\mathcal D,\ \|Z\|_\infty\le1).
 \end{split}                                                       \tag{20}
\]

## 7. Moving the algebra to dimension \(d\)

We still have the partial isometry \(Y:V\to\mathscr K\) of §4. Put \(P=YY^*\). Then \(\sqrt{E_W(P)}\le2\sqrt{\mathcal I_W(Y)}\) by expansion with both signs of the action. By (17) and (20), \(P\) is within \(2^{-115}\) in 2-norm of a positive contraction of \(\mathcal D\). Rounding \(E_{\mathcal D}P\) at \(1/2\) gives a projection \(e\in\mathcal D\) within \(\theta=2^{-113}\) of \(P\). For example, in a diagonal basis of \(E_{\mathcal D}P\) compare its eigenvalues with 0 and 1 weighted by the diagonal entries of \(1-P,P\), as in (7). Thus \(|\tau(P)-\tau(e)|\le\theta^2\).

### The rank adjustment

We need a projection \(R\le e\) of rank at most \(d\) such that \(R\mathcal D R\) is an algebra and **each of its contractions has a contractive lift** in \(\mathcal D\). Taking any subprojection would not ensure this.

If \(\operatorname{rank}e\le d\), take \(R=e\). Otherwise the excess is a positive integer at most \(\theta^2 d\), so \(1/\sqrt d\le\theta\). Decompose \(e\mathcal D e\) as a direct sum of \(M_a\otimes I_b\) on the support of \(e\), as in [NORMALIZATION §6.1](NORMALIZATION.md). Remove entire summands until the remaining excess fits in one summand, allowing that summand to be the entire remainder. Within that summand remove the smallest multiple of \(\min(a,b)\) covering the excess, by trimming the **other** tensor factor. The overshoot is less than \(\min(a,b)\le\sqrt{3d}\). If the matrix factor is trimmed, lift by extending the matrix by zeros. If the multiplicity factor is trimmed, lift by keeping the same matrix on all copies. This proves both properties of \(R\). In either case
\[
   \tau(e-R)\le\theta^2+\sqrt3\,\theta\le 2\theta,\qquad
              \|R-P\|_2\le\sqrt{2\theta}+\theta<2^{-54}.            \tag{21}
\]

Take a polar partial isometry of \(RY\) and extend it to \(Z:V\to\mathscr K\) with \(ZZ^*=R\). This is possible since the rank is at most \(d\). If the singular values of \(RY\) are \(\sigma_j\in[0,1]\), then \(\operatorname{Re}\operatorname{Tr}(Z^*Y)=\sum\sigma_j\ge\sum\sigma_j^2=\operatorname{Tr}(RP)\). Therefore
\[
 \|Z-Y\|_2\le\|R-P\|_2<2^{-54},\quad
 \sqrt{\mathcal I_W(Z)}\le2^{-53},\quad
 \tau(1-Z^*Z)\le 21\gamma+2^{-108}<2^{-107}.
\]
For the second estimate use the intertwining triangle inequality, and for the third use the squared distance of projections to bound their trace difference. Set
\[
             A= Z^*(R\mathcal D R)Z+\mathbb C(1-Z^*Z).
\]
This is now a unital algebra on the original space. Let \(\Pi_A\) be its trace expectation. For every contraction \(x\), the contraction \(YxY^*\) has root \(W\)-energy at most \(\sqrt{E_U(x)}+2\sqrt{\mathcal I_W(Y)}\). Also
\[
 \|x-Z^*YxY^* Z\|_2
      \le2\sqrt{\tau(1-p)}+2\|Z-Y\|_2 \le 2^{-52}.
\]
Applying the first part of (20) to \(YxY^*\) and compressing by \(Z\) bounds distance to \(A\). For any contraction of \(A\), lift its first component contractively to \(\mathcal D\) and use (20) in the other direction. The root \(U\)-energy is at most \(2^{-116}+2\sqrt{\mathcal I_W(Z)}+\sqrt{\tau(1-Z^*Z)}\). We obtain with \(\zeta=2^{-48}\)
\[
 \boxed{\begin{aligned}
 \|x-\Pi_A x\|_2&\le 1024\sqrt{E_U(x)}+\zeta &&(\|x\|_\infty\le1),\\
 \sqrt{E_U(x)}&\le\zeta &&(x\in A,\ \|x\|_\infty\le1).
 \end{aligned}}                                                     \tag{22}
\]
All spaces have now returned to the original normalization. The only assumption on \(\Phi\) beyond (3) used here was that it is a convex average of conjugations. The same proof works for a trace-preserving unital completely positive map since its finite amplifications are contractive.

## 8. The two-algebra computation

Take \(A\) from \(H\) and \(B\) from \(G\). Contractions of \(B\) have every \(G\)-displacement at most \(6\zeta\), and root \(H\)-energy at most \(\sqrt{9/5}\,\zeta\). Thus every unitary of \(B\) is within \(\eta_b=2^{11}\zeta\) of \(A\). By [NORMALIZATION §6.3](NORMALIZATION.md), for each entry \(g\) of \(G\) average \(g^*\) over conjugations by \(B\)-unitaries and polar-complete in \(B'\). The resulting unitary \(U_g\) is within \(12\zeta\) of \(g^*\). This use of \(g^*\) fixes the direction in which to apply the reverse estimate.

Contractions of \(A\) have every \(H\)-displacement at most \(5\zeta\). Therefore for such a contraction \(a_0\), §2 implies
\[
             d_h(g^*a_0 g)\le 80\zeta+2^{13}\delta\le96\zeta\quad(h\in H).
\]
The distance of \(U_g a_0 U_g^*\) to \(A\) is at most \((1024\cdot48+1+24)\zeta\le r_b=2^{16}\zeta\). Use \(\rho_b=r_b+2\eta_b\le 2^{17}\zeta\). A contraction with all \(U_g\)-displacements at most \(4\rho_b\) has each original displacement at most \(4\rho_b+24\zeta\). Its distance from \(B\) is at most
\[
                    1024(4\rho_b+24\zeta)/2+\zeta\le\gamma_b=2^{29}\zeta .
\]
Applying [NORMALIZATION (8)](NORMALIZATION.md) and undoing the unitary edit gives
\[
      r_A(t)\le24\rho_b+4\gamma_b+4\eta_b+24\zeta\le2^{32}\zeta .
\]
Finally \(z=y^3\) commutes with \(a,r\) up to \(\delta\). Since it commutes with \(y\) exactly, its displacements under \(a,b,c,d_1,e_0\) are at most \(3\delta\). The contraction \(\Pi_A z\) is within \(2\zeta\) of \(z\). Conjugate it by \(t\) and take expectation again, at cost at most \(2^{32}\zeta\). The result belongs to the unit ball of \(A\), on which \(d_{d_1}\le5\zeta\). Thus the marked commutator has distance at most
\[
                   5\zeta+2(2\zeta+2^{32}\zeta)<1/2
\]
from identity. This proves (1). Substituting \(\delta=2^{-19000}\) into [SQUARES §5](SQUARES.md) gives (2).

The improvement relative to the draft comes from using the rank adjustment only for a nearby **algebra**. It need not preserve the original list of coordinates or their individual locations. The endpoint and the finite Gram calculation should be distinguished from a fully formal Lean proof of the intermediate analysis.

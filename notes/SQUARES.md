# Four-coordinate incidence games and a quantitative extraction

This is a proof for the phase-two games, with the finite group input isolated at the end. The distinction between the two directions matters here. We can choose a tracial strategy to win perfectly. A competing finite strategy may use arbitrary dimensions, POVMs and a nonmaximally entangled state.

## 1. Test format

Use [crown71_tests.tsv](crown71_tests.tsv) or [crown78_tests.tsv](crown78_tests.tsv). Sample a line after the header uniformly and send its two one-based questions to Alice and Bob respectively. Their answers \(a,b\) are in \(0,1,2,3\). Accept iff bit \(4a+b\) of the hexadecimal mask is set. Bit zero is least significant. The descriptions [crown71.json](crown71.json) and [crown78.json](crown78.json) give all the mathematical data for verifying these masks.

In the proof use **zero-based** coordinates \(0,1,2,3\) in Gray order \(00,01,11,10\). Write \(s(a)=((-1)^{\lfloor a/2\rfloor},(-1)^a,(-1)^{\lfloor a/2\rfloor+a})\). There are three matchings, indexed by \(m=0,1,2\) in this order,
\[
             (01,23),\qquad(12,03),\qquad(02,13).
\]
A sign \(s_m\) thus corresponds to flipping the second bit, the first bit or both. For a side of a matching, “pair” means its two endpoints.

* The first three questions of Alice are rows of the magic square
  \[
         \begin{pmatrix} A&B&AB\\ C&D&CD\\ E&F&EF\end{pmatrix}.
  \]
  The first three questions of Bob are its columns. Both report the first two signs of their answer and their product, with the product negated just in Bob's last column. On each of the nine pairs require agreement at the common cell.
* Bob's other questions are boxes. Each contains two directed labels on opposite sides of one matching. A box entry \((i,j,z)\) with \(i<j\) uses name \(|z|\) from [the short program](crown_core.tsv), oriented from \(i\) to \(j\) for \(z>0\) and in reverse for \(z<0\). Zero denotes the identity. His first sign chooses the first or second side according as it is positive or negative, and his second sign reports the edge sign. Compare each box to Alice's first row. The reported pair must contain her coordinate. The magic columns already give three boxes of identity labels, with the sole adjustment that in the middle column a positive first sign chooses \(03\), the second listed pair. For these boxes the required comparison is already in the nine tests.
* Each remaining Alice question is a gate. Its records \((i,j,z,f)\) are directed, allowing \(i>j\). Convert to Bob's convention by reversing direction and negating \(z\) if needed. For the box carrying this entry, **if** the indicated pair was chosen, require Bob's second sign to be \((-1)^f s_m(a)\). If both sides of the same box occur, take the intersection of both conditions in the same question pair. An unused side imposes no restriction. The only questions are rows and gates on one side, columns and boxes on the other.

Every gate has at most one record on each unoriented side. It imposes the product law around every closed walk of its edge graph, since the product of the three matching signs is \(1\). More precisely, the matching of an edge is its nonzero difference in \(\mathbb F_2^2\). Along a closed walk these differences sum to zero, so the product of the corresponding characters is one. The edge-specific bits \(f\) therefore give the entire sign. The argument in §4 explains why these laws can be read on the same state even though a full gate and a box share only part of their measurements.

### The finite certificates of connectivity

The final 41 gates contain in order the cycles of [crown_core.tsv](crown_core.tsv), whose only nontrivial sign is on the last cycle. The other gates link orientation copies of each name. In a gate two oriented copies of the same name are linked if their start vertices are joined by an identity path, and likewise their end vertices, with equal sign bits. The path may be empty. For every name the graph on the copies used here is connected. There are at most 12 oriented copies in four vertices.

To certify exchange of the two endpoint spaces of each side, start with all six identity sides. In a triangle with one certified side, certify both remaining sides. In a quadrilateral with two **adjacent** certified sides, certify both remaining sides. A round uses only earlier rounds as inputs. [quad_game.py](quad_game.py) computes these certificates and checks the oriented links, core cycles and the signed equations. For crown71 the successive counts are 78 and 7, for crown78 the count is 85 in one round. Distinct boxes may use the same matching. The code counts each set of identical oriented occurrences just once. Choosing a maximum-weight pairing only reduces the number of question pairs.

## 2. The perfectly winning strategy

Use the negative central summand from [CROWN.md](CROWN.md) and its normalized trace, amplified to \(4\times4\) matrices. All measurements are by left and right multiplication on its trace Hilbert space with state the identity. The right action is an opposite action, which gives projective measurements and commutes with the left action. For two outcomes \(P,Q\) the probability is \(\tau(PQ)\).

For the frame, take \(A,B\) to read the two coordinate signs, \(C,D\) to flip respectively the second and first bits, \(E=AC,\ F=BD\). Then \(AC,BD\) commute, \(EF=-ABCD\), and all row and column comparisons hold. For a box, on the indicated pair \(ij\) use the sign projections
\[
 (E_{ii}+E_{jj}\ \pm\ E_{ij}\otimes U_z\ \pm\ E_{ji}\otimes U_z^*)/2,
\]
where the diagonal units include the identity on the coefficient algebra. Use \(U_{-z}=U_z^*\) and \(U_0=I\). These four projections, two on each pair, are a partition. A column of the frame gives exactly the two identity pairs as described above.

For a gate choose vertex unitaries \(V_i\) with \(V_iV_j^*=(-1)^f U_z\) for each record. They exist by filling along a tree and checking the remaining edges. For a linking gate use \(U_z\) on the source set and \(I\) on the target set. For a cycle use its signed equation, and the fourth vertex may be filled freely on a triangle. The checker verifies these choices directly by exact signs in the group. Take the ranges of the four columns
\[
                    \tfrac12(V_0,\ s V_1,\ st V_2,\ t V_3)^{\mathsf T},
                    \qquad s,t\in\{1,-1\}.
\]
These form a diagonal unitary times the real Hadamard basis. For any side their difference sign is precisely the character of its matching, so every forbidden product vanishes. The full tables [crown71.u8.gz](crown71.u8.gz) and [crown78.u8.gz](crown78.u8.gz) store one byte per joint answer with denominator 64, indexed by \(4x+a,4y+b\) in row-major order using zero-based questions. [Verification log](p2logs/quad-game.log). Substituting scalar 1 for every \(U_z\) and using unsigned columns gives finite strategies losing \(1/512\) and \(1/534\), respectively. These are ceilings on the possible gap.

## 3. State-dependent extraction from a general finite competitor

Here and below an error of a vector or operator applied to a vector is an **unsquared norm**. Let \(M\le1024\) be the number of tests and \(\ell\) the average loss. Set \(e=2\sqrt{M\ell}\), and first suppose \(0<e\le2^{-16}\). Each tested question pair has loss \(\le e^2/4\). The same estimates work with an upper bound on loss, so the case of zero loss follows by taking any positive upper bound. Use projective dilations of all measurements on the two local spaces, with the same initial state \(\psi\). For completeness, given effects \(P_a\), the map \(v\mapsto\sum_a\sqrt{P_a}v\otimes|a\rangle\) is an isometry and can be extended from the fixed input copy to a unitary of the enlarged space. Conjugating the answer projections by this unitary gives a PVM. The input embedding is the same for every question, and separate dilations on the two sides preserve all joint probabilities.

A sign is a selfadjoint unitary. Agreement of two signs on a test gives norm difference on \(\psi\) at most \(e\), by squaring and adding joint probabilities. Agreement of the corresponding projections gives error \(e/2\). On a gate comparison restricted to one Bob pair with projection \(Q\), the sign agreement bound is \(\|(S-B')Q\psi\|\le e\), where \(S\) is the signed gate observable and \(B'\) Bob's second sign. We use these facts only for comparisons actually made.

### 3.1. The magic frame

Use the symbols of the magic square for Alice's signs and a prime for the corresponding Bob signs. Write \(X\simeq_\delta Y\) for \(\|(X-Y)\psi\|\le\delta\). If \(R\) has an opposite-side unitary \(R'\) with \(R\simeq_\lambda R'\), then \(XR\simeq_{\delta+2\lambda}YR\) for contractions \(X,Y\) on the same side as \(R\) with \(X\simeq_\delta Y\). Move \(R'\) to the left using commutation. Products of mirrored unitaries have reversed mirrors with error at most the sum, by telescoping. These rules require no assumption on Schmidt coefficients.

Column matching gives \(AC,CA\simeq_{3e}E\), \(BD,DB\simeq_{3e}F\) and \(EF\simeq_{3e}-(AB)(CD)\). For example \(AC\psi\) is within \(2e\) of \(C'A'\psi\), and \(C'A'=E'\). Thus \(ACBD\simeq_{8e}EF\) by replacing \(BD\), then \(AC\) with the right factor \(F\). Cancelling \(A\) on the left and \(D\) on the right using its mirror gives
\[
                  CB\simeq_{13e}-BC .
\]
The same comparison of \(BDAC\) with \(FE=EF\) and \(-BADC\) gives \(DA\simeq_{13e}-AD\). Also \(CA\simeq_{6e}AC\) and \(DB\simeq_{6e}BD\).

Let \(E_i\) be the exact first-row coordinate projections, \(v_i=E_i\psi\), and \(F_0,F_1,F_2,F_3=I,C,CD,D\), respectively. Let \(B_i\) denote the Bob mirror of \(F_i\) from the corresponding column, taking \(B_0=I\). For all \(i,j\), with \(\oplus\) denoting addition of the Gray bit strings,
\[
                    \|F_i v_j-B_i v_{i\oplus j}\|\le23e.              \tag{2}
\]
Indeed expanding \(E_j=(1\pm A)(1\pm B)/4\) gives errors \(0,6e,13e,21e\) for moving \(C\) past the four terms, including \(2e\) to pass the first error through the right factor. The resulting error is \(10e\). For \(D\) use the opposite ordering. Composing gives \(22e\) for \(CD\) including \(2e\) for the rightmost \(D\). Use one final mirror error. Thus all four norms differ by at most \(23e\) and \(\|v_0\|\ge1/2-23e\ge1/4\), since their squares sum to one.

### 3.2. A sign restricted to a coordinate pair

For a particular occurrence of a side \(ij\) write \(R\) for its Alice gate sign including the bit \(f\), \(B'\) for the Bob box sign, and \(Q\) for his pair selector. Both of Bob's operators come from one measurement. The coordinate comparison gives \(\|(E_i+E_j-Q)\psi\|\le e/2\). Therefore
\[
           \|R(v_i+v_j)-B'(v_i+v_j)\|\le2e.                         \tag{3}
\]
This holds for the magic flip occurrence of an identity edge too. For any two distinct coordinates \(i,j\), a Bob projection \(P\) from the first sign of a magic column separates them, with \(\|(1-P)v_i\|,\|P v_j\|\le e/2\). Indeed the corresponding row-one sign separates them and agrees on \(\psi\) within \(e\). Consequently for any Alice contraction \(T\),
\[
 \|T v_i-P T(v_i+v_j)\|\le e,\qquad
 |\langle T v_i,T v_j\rangle|\le e.                                \tag{4}
\]
For the second estimate split the inner product using \(P,1-P\). With \(T=(1-E_i-E_j)R\), (3) and (4) show that \(R v_i\) is within \(3e\) of the \(ij\) space. Also **two occurrences of the same signed edge label on this pair** have their \(R v_i\)'s within \(6e\), by applying the selector to both sums in (3). These estimates use the same Bob question for that edge, including its pair and its sign. We never require \(R\) to have a mirror on the entire original state.

### 3.3. Propagation

Call the occurrence an exchange to accuracy \(a\) if \(\|R v_i-B' v_j\|\le a\) and likewise with \(i,j\) reversed. Either inequality implies the other by applying the commuting involutions \(R,B'\). By (2)–(4) the identity edges satisfy this with \(a=32e\), including all their gate occurrences.

Suppose first that \(R v_i\) has leakage \(\|(1-E_j)R v_i\|\le b\). Then \(\|E_j R v_i\|^2\ge\|v_i\|^2-b^2\). By (3) and (4) with \(T=E_jR\),
\[
 \|E_j R v_j\|^2
 \le(\|v_j\|+2e)^2-\|v_i\|^2+b^2+2e\le b^2+80e.
\]
Projecting (3) onto \(E_j\), and including the leakage of \(R v_i\), proves exchange with error at most \(2b+11\sqrt e\).

In a triangle suppose \(ij\) is known to accuracy \(a\), with \(ik,jk\) to be proved. The product of two gate signs is the third up to the prescribed sign. Therefore \(R_{ik}v_i\) is within \(a\) of \(\pm B'_{ij}R_{jk}v_j\), by replacing \(R_{ij}v_i\). The two vectors lie within \(3e\) of the \(ik\) and \(jk\) spaces respectively. Bob's sign preserves every Alice space. Thus each has leakage at most \(a+6e\) outside \(k\), by projecting onto the two complementary spaces and adding. In a square \(i,j,k,l\) with \(ij,jk\) known, use
\[
             R_{li}R_{ij}=\pm R_{lk}R_{kj}.
\]
Apply to \(v_j\). The vectors \(B'_{ij}R_{li}v_i\) and \(\pm B'_{jk}R_{lk}v_k\) are within \(2a\) and have leakage at most \(3e\) outside \(il,kl\) respectively. Hence both unknown sides have leakage at most \(2a+6e\) outside \(l\) on the relevant input. In either case include \(6e\) to reach all other occurrences using (4). A common update is
\[
                    a_{\rm new}=4a+32\sqrt e.
\]
After two rounds all sides have error at most \(2^{10}\sqrt e\). This explains the adjacency and depth requirements of the finite checker.

### 3.4. Reading one common unitary per name

Normalize \(\xi=v_0/\|v_0\|\). On Alice's **entire** space use the unitary
\[
                         V_{ij}=F_i R_{ij} F_j.
\]
Reversal means adjoint. By (2) and exchange, \(V_{ij}\xi\) is within \(\eta=2^{13}\sqrt e\) of the Bob unitary \(B_j B'_{ij} B_i\) applied to \(\xi\). This follows by three substitutions, commuting previously introduced Bob operators past Alice's operators, and using the factor at most four for normalization. The mirror depends only on the directed edge and box, so corresponding occurrences differ by at most \(2\eta\) on \(\xi\). For an identity side the magic flip has \(F_i R_{ij} F_j=I\) exactly, since the flips form a representation of the four-element group. Thus a gate occurrence of an identity differs from \(I\) by at most \(2\eta\) on \(\xi\).

The product of these full unitaries along a closed walk in a single gate is **exactly** its prescribed sign on the entire Alice space. The intervening \(F_i\)'s cancel in pairs and the outer ones cancel around the scalar sign. For a link in §1 take a walk consisting of the first directed copy, an identity path, the reverse second copy and a second identity path. Choose paths of length at most three. The sign is positive. Replace the at most six identity sides by \(I\), at cost at most \(2\eta+2\cdot7\eta\) each by the right-factor rule on \(\xi\). Cancel the common right unitary at cost at most \(2\eta\). Thus linked occurrences agree to \(98\eta\). Passing through at most eleven links, and changing occurrences as needed at \(2\eta\) per change, gives \(2^{11}\eta\) for any two directed copies of one name. This also works for reversed copies by reversing each walk.

Choose one \(V\) per positive name, using its adjoint for a negative occurrence. Replace each of at most four factors in a main cycle by its chosen copy, including the cost to pass through a suffix of at most three factors. The error is at most \(4(2^{11}+6)\eta\le2^{14}\eta\). We now have 27 Alice unitaries with unitary Bob mirrors and the 41 cycle errors on \(\xi\), all with error at most
\[
                   \theta=2^{30}\ell^{1/4}.                        \tag{5}
\]
Indeed \(\sqrt e\le8\ell^{1/4}\). The mirrors may be noncommuting and no synchrony assumption has been introduced.

## 4. A single matrix corner for all the tests

This step is included to make the power of the loss explicit. Write \(\xi\) as a rectangular coefficient matrix \(T\), with \(\|T\|_F=1\), using the ordinary Frobenius norm. The mirrors give \(\|UT-TW\|_F\le\theta\) for each name, with \(W\) the transpose of the unitary mirror. For each of the 41 residuals \(Z\) (product minus signed identity) one has \(\|ZT\|_F\le\theta\).

Put \(D=(TT^*)^{1/2}\). Then \(\|[U,D]\|_F\le\sqrt2\theta\). Indeed, compare the two Hermitian matrices with upper blocks \(UT\) and \(TW\), lower blocks their adjoints and diagonal blocks zero. Their absolute values have upper diagonal blocks \(UDU^*\) and \(D\). Taking the absolute value does not increase Frobenius distance between Hermitian matrices. To see this in an eigenbasis of the first on the left and of the second on the right, the squared differences of eigenvalues are weighted by the squared overlaps, and replacing both eigenvalues by their absolute values only decreases each difference.

For \(P=P_s=1_{(s,\infty)}(D^2)\), integrate over \(s\ge0\). All integrals are finite sums. In a diagonal basis with \(D_{ii}=d_i\),
\[
 \int\|[U,P]\|_F^2=\sum_{ij}|U_{ij}|^2|d_i^2-d_j^2|
 \le 2\|[U,D]\|_F,\qquad
 \int\|ZP\|_F^2=\|ZT\|_F^2,\qquad \int \operatorname{rank}P=1 .
\]
The first estimate uses Cauchy–Schwarz and \(\sum |U_{ij}|^2(d_i+d_j)^2\le4\). Suppose \(\theta\le1\). The integral of the sum of the first two costs over all names and all residuals is at most \((27\cdot3+41)\theta\). Therefore there is a nonzero \(P\) at which this sum is at most \(128\theta\operatorname{rank}P\).

Complete each polar factor of \(PUP\) to a unitary \(U_P\) on this **same** corner, extending by zero. With singular values \(\sigma_i\) of the compression,
\[
 \|UP-U_P\|_F^2=\sum_i 2(1-\sigma_i)
 \le2\sum_i(1-\sigma_i^2)=\|[U,P]\|_F^2 .
\]
Both off-diagonal blocks have equal squared Frobenius norms by unitarity. The adjoint estimate follows with the same choice. Telescope a cycle of at most four letters, keeping its rounded suffix in the corner. Including the original residual \(ZP\), the normalized 2-norm error on **each** signed equation is at most
\[
  5\sqrt{128\theta}\le 2^6\sqrt\theta\le\lambda,\qquad
  \lambda=2^{22}\ell^{1/8}.                                      \tag{6}
\]

## 5. From the 41 equations to the geometric inputs

All bounds in this section are in units of \(\lambda\) for the **unsquared** normalized 2-norm. On unitaries this is a bi-invariant distance. A stored name and its desired expression will be distinguished by a prime on the stored name. Keep \(a,r,t,y\) unchanged. Use the notation \( {}^x h=xhx^{-1}\), \([x,h]={}^xh\,h^{-1}\) and
\[
 b={}^ya,\quad c={}^yb,\quad z=y^3,\quad d={}^rc,\quad e_0={} ^{r^{-1}}c,
 \quad u={}^rt,\quad v={} ^{r^{-1}}t,\quad p=[t,u],\quad q=[u,v].
\]
An inverse preserves an error, a product adds errors and a conjugator is paid twice.

* Rows 1–9 give \(b',c',z',d',e_0',u',v'\) errors \(1,2,1,3,3,1,1\) respectively, and \(z\) commutes with \(a,r\) to error 3 each. Rows 10–12 give \(i'\) within 1 of \(a^3\), \(k'\) within 3 of \(a^6\) and \(a^{19}\) within 10 of the identity. Rows 13–16 give errors \(1,1,3,11\) for \(r^3,[r,a],[r,b],[c,d]\).
* Each two-row commutator program \(w'=YX,\ n'=XY(w')^{-1}\) adds at most 2 to twice the sum of the input errors. Thus \(n'\) is within 4 of \([a,b]\). Its centralities with \(a,b\) cost at most 11 each. Likewise \(p',q'\) have errors 4 and 6. The relation \([q,p]=u\) has error at most \(2+2(6+4)+1=23\). The two centralities of \(p\) have errors at most 11.
* The four fixed-point equations of \(t\) on \(a,b,c,e_0\) cost at most 7. The stored \(f'\) is within 4 of \({}^td\). The stored \(h'\) is within \(1+4+2\cdot3=11\) of \([c,a]\), because \({}^{y^{-1}}a\) is within 3 of \(c\) and \({}^{y^{-1}}b=a\). Also \(j'\) is within 10 of \([b,d]\). The motion equation \({}^td=[[c,a],[b,d]]\) has error at most \(4+2+2(11+10)=48\).
* Put \(l={}^tz\) and \(g={}^dl\). Then \(l',g'\) are within 2 and 9 of \(l,g\) respectively. The marked word is \(gl^{-1}\). If it is within \(1/2\) of the identity, \(g'\) and \(l'\) are within \(1/2+11\lambda\) of one another in actual norm. So the distance of \([g',l']\) from the identity is at most \(1+22\lambda\). Row 41 places it within \(\lambda\) of the negative identity. These estimates contradict distance 2 when \(23\lambda<1\).

Consequently it suffices to prove the following matrix assertion at one tolerance \(0<\delta\le 2^{-10}\). If all the unsigned geometric inputs above (including the two separate centralities of \(z\)) hold to unsquared error \(\delta\), then \(\|[d,{}^tz]-I\|_2\le1/2\). Given that assertion, a valid gap for **either** game is
\[
                       (\delta\,2^{-28})^8 .
\]
Indeed (6) then gives \(\lambda\le\delta/64\), and both smallness conditions on \(e,\theta\) hold. Taking a supremum over finite competitors preserves the non-strict bound on their scores. This last implication does not by itself provide the matrix tolerance.

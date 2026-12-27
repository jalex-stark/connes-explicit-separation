# Three questions and a sign that matrices cannot see

*A guided proof of an explicit separation between finite-dimensional and commuting correlations*

Jalex Stark

> **Draft, not peer reviewed.** Appendix A states which claims are machine-checked and how this paper was produced.

**Abstract.** We describe an explicit two-player nonlocal game \(D\) with three questions per player, asked uniformly, and 61 and 58 answers, whose commuting-operator value is 1 and whose value over all finite-dimensional tensor-product strategies is at most \(1-2^{-590}\). Three questions per player is the least possible: every game with commuting value one and finite-dimensional value below one has at least three questions on each side. So \(D\) witnesses, with the smallest possible question sets, the separation \(C_{\rm qa}\ne C_{\rm qc}\) proved by Ji, Natarajan, Vidick, Wright and Yuen. For comparison, the smallest explicit such game with a stated gap that we know of from earlier work, due to Gao, Yu and Zhi, has 1,417,152 × 1,889,684 questions, 8 × 2 answers and a gap of at least \(2^{-2^{50003}}\); \(D\) trades larger answer sets for nine question pairs and a single-exponential gap. The game nests two Mermin–Peres magic squares in front of a table of tests for a finitely presented group in which a central involution cannot survive in approximate matrix models. The paper is a guided proof of this theorem. All results are formalized in an accompanying Lean 4 development, which also proves, without prose proofs here: the bound \(1-2^{-302}\) for the same game; a companion explicit game with 150 × 86 questions, 3 × 2 answers and gap \(2^{-1235}\); lower bounds on the size of any such game; and results at constant gap, including a game with finite-dimensional value below \(1/2\) whose two questions and two answers together occupy at most 566,382 bytes, and one with finite-dimensional value at most \(0.495\), independent uniform 31-bit questions and answers shorter than \(2^{10393}\) bits (the constant-gap games are far too large to write down, and some of their components are selected by classical choice). The formal proofs and most of this text were produced by AI systems, and the text has not been peer reviewed (Appendix A).

The referee wants to ask about a long list of equations, but can send each player only one of three numbers. Where can the extra questions come from? **Let the players supply them.** Have them play a magic square, use their answers to choose a second square, then use both answers to choose an equation to check. Rigidity makes it possible to read all the resulting tests on one common state. The equations describe a group in which a change of coordinates moves a boundary. In matrices, two spectral gaps force that boundary to stay put. Two switches at different boundaries anticommute. Two switches at the same boundary agree. This difference of one sign is what the referee detects.

## 1. A cartoon proof

Imagine for the moment that a perfect score is the only score we care about, that all measurements are ideal, and that a referee can test a group presentation directly. We will give back all three privileges.

### How to lose a sign

Write \({}^g h=ghg^{-1}\) and \([g,h]={}^g h\,h^{-1}\).
Suppose a group contains a subgroup \(H\), an element \(t\) and an element \(z\) with
\[
                 tHt^{-1}\subseteq H,\qquad [z,H]=1 .
\]
Pick \(d\in H\). Does \(d\) commute with \(tzt^{-1}\)?

Try moving the question back through \(t\). We need \(z\) to commute with \(t^{-1}dt\). The inclusion we have goes the wrong way.

In a finite-dimensional unitary representation there is an easy way past this difficulty. Let \(A\) be the vector space of matrices commuting with the image of \(H\). Then
\[
            t^{-1}At\ \subseteq\ A,\qquad
            \dim(t^{-1}At)=\dim A .
\]
So \(t^{-1}At=A\). We may now go **forwards** and conclude
\[
                 z\in A\quad\Longrightarrow\quad tzt^{-1}\in A
                 \quad\Longrightarrow\quad [d,tzt^{-1}]=1.             \tag{1}
\]
That is the whole finite-dimensional argument for exact representations.

Can the last commutator be nontrivial somewhere else? Picture a set \(L\) preserved by \(H\), with \(d(tL)\ne tL\). Put a switch \(z_L\) at \(L\) and let conjugation move its label. Arrange that every switch squares to one, and that interchanging two different switches costs a central sign \(J\), with \(J^2=1\) and \(J\ne1\). Set \(z=z_L\). Then
\[
 \begin{aligned}
       tzt^{-1}&=z_{tL},\\
       d(tzt^{-1})d^{-1}&=z_{dtL},\\
       [d,tzt^{-1}]^2&=(z_{dtL}z_{tL})^2=J .                         \tag{2}
 \end{aligned}
\]
Keep just the part of the regular representation on which \(J=-I\). Equation (2) holds there. Equation (1) says that **the group has no finite-dimensional representation with \(J=-I\)** on a nonzero space.

### How to ask for the sign

Suppose Alice and Bob could be asked for a row and a column of a table of tests for (2). The regular representation gives two commuting sets of operations, multiplication on the left and multiplication on the right. On the normalized projection of the identity vector to the negative summand, applying a letter on the left has the same effect as writing it on the right. The players can therefore agree on every shared entry, including the sign.

Now take away the large question sets. Send Alice a row \(x\) and Bob a column \(y\) of a three-by-three magic square. Each must return the three bits on that line, encoded by two bits since the parity is fixed. They must agree at the crossing. Each row has even parity. The first two columns have even parity and the last has odd parity. A prewritten square would give two different parities for the sum of its nine bits, so the players cannot simply agree in advance on all the crossings. Quantum measurements can pass this test.

Ask them, in the **same** reply, to play a second square whose line is specified by their own first answer and question. Their first and second answers together name a place in our table. The last part of each reply answers the question at that place.

Here is the tempting idealization. Peel off the two perfect squares and pretend that every compatible pair of their answers leaves the same auxiliary state, up to known local changes of coordinates. Every old test has been assigned at least one such pair. A perfect finite strategy would therefore give a perfect strategy for the whole old table on that state. Read its letters as matrices. Equations (1) and (2) give
\[
                I=[d,tzt^{-1}]^2=J=-I.
\]

### The point where the cartoon fails

A finite-dimensional strategy could lose one game in a million, then one in a billion, with its dimension increasing all the time. There might be no perfect finite strategy and still be no gap in the scores. Worse, the near equalities obtained from the game hold on **one vector**. Cancelling that vector as though it were a well-conditioned invertible matrix would introduce exactly the dimension dependence we cannot afford.

The key task is to make (1) survive these two changes. Once we can do that, the only job of the squares is to deliver the tests to the same vector.

## 2. Road map and statement

**Theorem.** There is a game \(D\) with three questions per player, all nine pairs equally likely, and 61 answers for Alice and 58 for Bob, such that
\[
                  \omega_{\rm qc}(D)=1,\qquad
                  \omega_{\rm q}(D)\le 1-2^{-590}.
\]
The question counts are individually minimal for a game with commuting value one and finite-dimensional value strictly below one (§5.6). No minimality of the answer counts or sharpness of the exponent is asserted.

Here \(\omega_{\rm q}\) is the supremum of the score over finite-dimensional tensor-product strategies and \(\omega_{\rm qc}\) the supremum over commuting-operator strategies; both are defined precisely below.

**Formal counterparts.** The statement is the Lean theorem `MIPStar.Connes.Double.First.closed`, whose conclusion includes the sizes, the two values and the minimality of both question counts; `Double.First.uniform` says that all nine question pairs have weight one. The prose proof of §§3–5 establishes the *existence* of a gap assuming the quoted internality theorem of Alekseev, Liu and Thom, and explains the exponent 590, for which §5.5 describes two quantitative lemmas whose detailed proofs are in Lean. For the same game the Lean theorem `Phase3Gap.Fjord.paper` gives
\[
                  \omega_{\rm q}(D)\le 1-2^{-302}.
\]
That sharper bound uses refined estimates and has no prose proof. So there are two numbers for one game: 590, which this paper explains, and 302, which is the best bound that is machine-checked. Appendix A says what has been checked.

**Companion theorem.** There is a game \(C\) with 150 questions for Alice, 86 for Bob, three answers for Alice and two for Bob, and at most 424 weighted question pairs, such that
\[
                  \omega_{\rm qc}(C)=1,\qquad
                  \omega_{\rm q}(C)\le 1-2^{-1235}.
\]
This is `MIPStar.Connes.Clip57.separation`; the sizes are the theorem `Clip57.sizes`. Evaluating the game gives exactly 424 pairs, all of weight one, and 1,546 winning tuples. It is discussed in §6.3. It uses the same group and an earlier, weaker form of the finite obstruction (tolerance \(2^{-568}\) in place of \(2^{-206}\) in (5)), which accounts for the smaller gap.

**Constant gap (Lean only).** There is a game with commuting value one, finite-dimensional value below \(0.499999\), at most \(2^{1424048}\) questions and at most \(2^{841480}\) answers for each player. Sent as fixed-length strings, the two questions and two answers of a play occupy at most 4,531,056 bits, or 566,382 bytes. This is the Lean theorem `GapFormal.HalfGap.half_gap_bytes`, which states only that such a game exists. The next two results are about games with names in Lean. The Lean game `GapFormal.scalePriceGame` has commuting value one, finite-dimensional value below \(0.499978\), at most \(2^{2060303}\) questions and at most \(2^{1268503}\) answers for each player. Sent as fixed-length strings, the two questions and two answers of a play occupy at most 6,657,612 bits, or 832,202 bytes when each of the four messages is rounded up to whole bytes. The Lean game `GapFormal.questions31Game` has \(2^{31}\) questions for each player, all pairs equally likely, commuting value one, finite-dimensional value at most \(0.495\) and answers of fewer than \(2^{10393}\) bits. The results about these two games are the Lean theorems `GapFormal.scale_price_bytes`, `GapFormal.questions31` and `GapFormal.questions31_answers`; §8 states them precisely, and no proof is given in this paper.

**What "explicit" means.** We call a game explicit when it is given by a finite table that one can print: in the formal development, a named computable term. The games \(D\) and \(C\) and the seven games of Appendix B are explicit in this sense. The constant-gap games `scalePriceGame` and `questions31Game` are specific named games, but not explicit in this sense: their Lean definitions are noncomputable, because a few components (encodings, enumerations, families of masks or lists) are selected by classical choice from finite, explicitly described sets; no executable referee is provided; and the games are far too large to print. The 566,382-byte result states only that a game exists; its witness, built in the same noncomputable way, has no name. Throughout, "commuting value one" means that the supremum over commuting-operator strategies equals one. For \(D\), §4.5 describes a strategy that attains it; the headline Lean theorems state the supremum, and a separate one (`Attain.perfect_realization`) that it is attained.

**How this compares with the state of the art.** The quantity compared in the first four rows is the same throughout: a game with commuting-operator value exactly 1, and an upper bound on its value over all finite-dimensional tensor-product strategies (equivalently over \(C_{\rm qa}\)).

| Work | Questions | Answers | Bound on \(\omega_{\rm q}\) when \(\omega_{\rm qc}=1\) | Formal status |
|---|---|---|---|---|
| Ji, Natarajan, Vidick, Wright, Yuen (arXiv:2001.04383) | sizes not stated | sizes not stated | \(\le 1/2\) | none |
| Gao, Yu, Zhi (arXiv:2610.10248), binary linear system game | 1,417,152 × 1,889,684 | 8 × 2 | \(\le 1-2^{-2^{50003}}\) | Lean, by its authors |
| This paper, companion game \(C\) | 150 × 86 | 3 × 2 | \(\le 1-2^{-1235}\) | Lean (Appendix A) |
| This paper, main game \(D\) | 3 × 3 | 61 × 58 | \(\le 1-2^{-590}\) (prose and Lean); \(\le 1-2^{-302}\) (Lean only) | Lean (Appendix A) |
| Gao, Yu, Zhi (arXiv:2612.09484) | 8 (synchronous) | 2 | separates \(C^s_{\rm qa}(8,2)\) from \(C^s_{\rm qc}(8,2)\) by a linear functional, which need not come from a game of commuting value one; no numerical gap | Lean 4, by its authors (their §5) |
| Wang, Zhi (arXiv:2610.01536) | not a game | not a game | degree-72 polynomial in six variables, trace \(\ge 3/4\) on matrices and \(-1\) in a group von Neumann algebra; approximation threshold \(2^{-2^{55226}}\) | paper proof |
| Coladangelo, Stark (Nat. Commun. 11:3335, 2020) | 4 × 5 | 3 × 3 | a different, lower separation: \(C_{\rm q}\ne C_{\rm qs}\) | paper proof |

So, relative to the smallest earlier explicit game with a stated gap that we know of (second row), the game \(C\) reduces the question sets from about \(1.4\times10^{6}\) by \(1.9\times10^{6}\) to 150 by 86, reduces the answer sets from 8 × 2 to 3 × 2, and improves the proven lower bound on the gap from \(2^{-2^{50003}}\) to \(2^{-1235}\). The game \(D\) reduces the questions further to 3 by 3, which §5.6 shows is the least possible on each side, and improves that bound to \(2^{-590}\) (\(2^{-302}\) in Lean), but uses 61 × 58 answers where Gao, Yu and Zhi use 8 × 2.

The comparison has limits, and the earlier papers prove things this one does not. Ji et al. obtain a constant gap and the whole of \(\mathrm{MIP}^*=\mathrm{RE}\); our gaps are tiny. Gao, Yu and Zhi's game is a binary linear system game, a much more rigid class, and they compute its classical value exactly; their second paper settles the synchronous two-answer case at four questions and separates at eight, a regime our games do not address; Wang and Zhi's polynomial is a statement about traces with no counterpart here. The group used in this paper is a variant of the ones in those papers (§9), and part of the Lean development is a port of Gao, Yu and Zhi's. Earlier still, Slofstra separated \(C_{\rm qs}\) from \(C_{\rm qa}\), and Alekseev, Liu and Thom supplied the analytic theorem on which the qualitative argument here rests. What is added here is the small number of questions, a single-exponential gap, and a machine-checked statement. The two-question obstruction of §5.6 is, for tensor-product strategies and exactly perfect play, a theorem of Gisin, Méthot and Scarani; we do not claim it is new. Section 9 discusses related work in more detail.

A correlation is a table of conditional probabilities \(p(a,b\mid x,y)\). The score in this game is
\[
        \operatorname{score}_D(p)=\frac19\sum_{x,y}
                    \sum_{(a,b)\text{ accepted at }(x,y)}p(a,b\mid x,y).
\]
In \(C_{\rm q}\) the players share a state on a tensor product of two finite-dimensional spaces and measure their own factors. In \(C_{\rm qc}\) they measure a state on one possibly infinite-dimensional space, with every Alice operator commuting with every Bob operator. The two values in the theorem are the respective suprema of this score. Section 4.5 describes a commuting strategy attaining one. Since the score is continuous, its correlation lies outside even \(C_{\rm qa}=\overline{C_{\rm q}}\).

The game is [this finite table](../data/double_table.txt). To try it before reading the proof, go to §4.3 with the [list of masks](../data/Weft/routes/braid41e.tsv) and the first paragraph of §4.2. The rest of §4 explains the design.

| What the cartoon took for granted | Where we pay for it |
|---|---|
| A boundary really moves, and the sign survives all the equations. | §3.1–3.2 constructs the crown group and its switches. |
| Dimension counting still works for approximate relations. | §3.3–3.5 replaces the dimension count by a statement about two commutants and explains the two spectral gaps. |
| A referee can test products of unitaries. | §4.1–4.2 builds a four-answer table out of projections. |
| Every old question can be asked, even though the players select it. | §4.3–4.5 gives the routing and the commuting strategy. |
| Conditioning on different answers leaves a single usable state. | §5.1–5.3 transports rejected events to a common state twice. |
| Relations on that state can be treated as ordinary matrix relations. | §5.4–5.5 explains the cut to matrices and closes the numerical bound. |

**A short route through the proof.** Read (4) as a black box the first time. After seeing the moving coefficient in §3.2, jump to the play in §4.3. The heart of the return journey is (14). It explains how to test all those equations on *one state*. The last cut in §5.4 then brings us back to (4).

There are two levels of conclusion. The limiting proof using ALT gives a strict separation without a number. It is a prose argument and is not what the Lean theorem formalizes. The finite proof uses the obstruction (5) at a specified tolerance. Section 5.5 explains that estimate, quotes the two quantitative lemmas proved in the accompanying Lean files, whose proofs are not reproduced in prose, and accounts for the exponent. Section 6 discusses alternatives. Sections 7 and 8 state the lower bounds and the constant-gap results, which are proved in Lean only. Section 9 is the related work. Appendix A gives the Lean statements, says what has been checked, and describes how the paper was produced.

## 3. The crown group

### 3.1. What must the shear do?

Start at the last line of (2). We want one motion \(d\) that moves the new boundary, and enough motions preserving the old one to have a spectral gap. We also want to *prove from a few relations* that \(tHt^{-1}\subseteq H\). A convenient way to do this is to have \(t\) fix all but one of the generators of \(H\), and give a formula inside \(H\) for what happens to that one.

Here is the entire presentation. Besides a central involution \(J\), take \(a,r,t,y\). The following are abbreviations.
\[
\begin{array}{lll}
 b={}^ya, & c={}^yb, & z=y^3,\\
 d={}^rc, & e={}^{r^{-1}}c,\\
 u={}^rt, & v={}^{r^{-1}}t, & p=[t,u],\quad q=[u,v].
\end{array}
\]
Write \(H=\langle a,b,c,d,e\rangle\) and \(K=\langle H,r,t\rangle\).
Impose the rows below. The labels in the left column explain why each row is there.

| Purpose | Relations |
|---|---|
| Orders and rotation | \(a^{19}=r^3=1,\quad [r,a]=[r,b]=1\) |
| Put \(z\) in the commutant | \([z,ra]=1\) |
| Angles inside \(H\) | \([c,d]=1,\quad [[a,b],a]=[[a,b],b]=1\) |
| Shears | \([t,p]=[u,p]=1,\quad [q,p]=u\) |
| Compress \(H\) | \([t,a]=[t,b]=[t,c]=[t,e]=1,\quad {}^td=[[c,a],[b,d]]\) |
| Mark the boundary | \([d,{}^t z]^2=J\) |

Indeed \(a=(ra)^{39}\) and \(r=(ra)^{19}\), so \(z\) commutes with both. Since it is a power of \(y\), it commutes with \(b,c\), hence also with \(d,e\). And \(y\) cycles \(a,b,c\). The element \(r\) fixes \(a,b\) and cycles \(c,d,e\). Thus \(r\) normalizes \(H\), and \(t,u,v\) each conjugate \(H\) into itself. We have proved every hypothesis of the dimension argument.

**A distinction that matters in the game.** Put \(\ell={}^t z\) and \(g={}^d\ell\). The small multiplication table asks for
\[
                             g\ell=J\ell g .                             \tag{3}
\]
Our concrete model satisfies this directly. For the obstruction, the unsigned relations alone will force \(g=\ell\), which makes (3) impossible at \(J=-I\). We never infer (3) from \((g\ell^{-1})^2=J\) for arbitrary unitaries. This is why either version of the sign test works in the argument.

### 3.2. A boundary one can see

Take three columns of coefficients on \(\mathbb Z^3\) over \(\mathbb F_{19}\), written \(f=(f_1,f_2,f_3)\). The functions need not have finite support. The symbols \(e_1,e_2,e_3\) denote the coordinate vectors of the lattice. Write \(T_m f(s)=f(s-m)\), and let \(E_{ij}(m)\) add \(T_m f_j\) to component \(i\). For distinct indices,
\[
                 [E_{ij}(m),E_{jk}(n)]=E_{ik}(m+n).
\]
This follows by applying the four additions and subtractions. It explains the nested commutator in the presentation. A sum of two lattice vectors is a product of translations, and a commutator lets us put that product in a specified matrix entry.

Take
\[
 a=E_{23}(0),\qquad b=E_{31}(0),\qquad c=E_{12}(3e_1).
\]
Let \(r\) rotate the three lattice axes cyclically and let \(t\) send \(e_2\) to \(e_2+e_1\), fixing \(e_1,e_3\). A lattice map \(A\) acts on coefficients by \(f(s)\mapsto f(A^{-1}s)\). Consequently \(d=E_{12}(3e_2)\), \(e=E_{12}(3e_3)\). The important calculation is
\[
\begin{array}{ccccc}
 [c,a]&=&E_{13}(3e_1), && [b,d]=E_{32}(3e_2),\\
 [[c,a],[b,d]]&=&E_{12}(3e_1+3e_2)&=&{}^td .
\end{array}
\]
The four other generators are fixed by \(t\). On the lattice itself \(t,u,v\) are the integer elementary shears \(12,23,31\), so \(p,q\) are \(13,21\) and \([q,p]=u\). The commuting pairs follow by disjoint multiplication of the matrix units. In the coefficient action \(a^{19}=1\) by the characteristic, and \([a,b]=E_{21}(0)\) commutes with \(a,b\).

To cycle \(a,b,c\), rotate the components with a displacement
\[
                 P f=(T_{e_1}f_3,T_{-2e_1}f_1,T_{e_1}f_2).
\]
The displacements add to zero, so \(P^3=1\). Under this rotation the exponent of \(E_{ij}\) gains the displacement of its new target minus that of its new source. This gives \(a\mapsto b\mapsto c\mapsto a\).

We can now choose our boundary. Give a monomial at \(m\) degree \(m_1+m_2+m_3\). Let \(L\) be the set of triples supported in the following degrees.

| Component | 1 | 2 | 3 |
|---|---:|---:|---:|
| Lowest allowed degree | 2 | 0 | 1 |
| Lowest degree after \(P\) | \(1+1\) | \(2-2\) | \(0+1\) |

Thus \(P L=L\). So too \(rL=L\) and \(aL=L\), since either sign of the addition from component 3 to component 2 preserves the lower bound there. This proves preservation by \(b,c,d,e\) as well.

Here is a witness to the failure of the reverse inclusion. Start with a single coefficient at the origin in component 2. Then
\[
 (0,\delta_0,0)\in L
 \ \xrightarrow{\ \ t^{-1}dt\ \ }\
 (\delta_{-3e_1+3e_2},\delta_0,0)\notin L .
\]
The new coefficient has degree zero in a component that requires degree at least two. Thus \(dtL\ne tL\). This one coefficient will account for the sign of the game.

**Building the switches.** Let \(G_0\) be the group of the motions just described, and order the orbit of \(L\) in any way. Attach one flag bit \(f(i)\) to each label \(i\) and an extra bit \(b_0\). The switch \(D_i\) adds \(f(i)\) to \(b_0\) modulo two, then toggles every flag strictly after \(i\). It leaves its own flag alone, so \(D_i^2=1\). If \(i<j\), exactly one order of the two operations changes \(f(j)\) before it is read. Hence \(D_iD_j=JD_jD_i\), where \(J\) flips just \(b_0\).

The chosen order need not be preserved by any motion. To make the switches transform correctly, store one more coordinate \(h\in G_0\). Motions act by left multiplication on \(h\), and \(z_i\) applies \(D_{h^{-1}i}\) to the flags. Now \({}^kz_i=z_{ki}\) by substitution. The extra flip \(J\) is central and visibly nontrivial. Put \(y=Pz_L\). The factors commute, so \(y^3=z_L\). Since \(z_L\) commutes with \(H\), \(y\) still rotates \(a,b,c\). We have constructed the promised model of (2) and (3).

Finally, in the left regular representation the projection \((1-J)/2\) has regular trace \(1/2\). Restriction to this nonzero summand makes \(J=-I\). In what follows we will also use the right regular action, which preserves the same summand.

### 3.3. The key lemma, with the gap calculation postponed

Use the normalized matrix norm \(\|X\|_2^2=\operatorname{Tr}(X^*X)/n\) in \(M_n\). A matrix approximation would be a sequence of unitary tuples, of possibly unbounded sizes, in which every relation has error tending to zero in this norm, with the sign interpreted as \(-I\).

**Key lemma (reversing the shear).** If the errors in the unsigned rows of §3.1 tend to zero, then
\[
               \|{}^d({}^t z)-{}^t z\|_2\longrightarrow0 .             \tag{4}
\]
The same holds with the two separate requirements \([z,a]=[z,r]=1\) in place of \([z,ra]=1\).

To see the consequence, set \(g={}^d\ell\) as above. The two products \(g\ell,\ell g\) are now both close to \(\ell^2\). Their sum has norm tending to two, whereas (3) would make it tend to zero. For the squaring version, \((g\ell^{-1})^2\) tends to \(I\), which has distance two from \(-I\). This rules out both kinds of matrix approximation.

**Proof of the lemma.** Suppose the conclusion fails and pass to a subsequence on which the distance stays bounded away from zero. Form the tracial matrix ultraproduct \(M\) along a free ultrafilter on this subsequence. Concretely, retain bounded matrix sequences, identify sequences at vanishing 2-distance along the ultrafilter, and take the ultralimit of their normalized traces. In \(M\) all the unsigned relations are exact. Put
\[
 A=H'\cap M,\qquad B=K'\cap M,\qquad
 S=\{a,b,c,d,e,r,t,u,v\}^{-1}.
\]
We have \(B=S'\cap M\subseteq A\). For each \(U\in S\) we have \(UAU^*\subseteq A\), exactly as in the cartoon. The dimension equality is gone.

Here we use two facts.

1. **Spectral gap.** For each of the five- and nine-element lists generating \(H\) and \(K\), the sum of squared displacements of a vector in any unitary representation bounds a positive constant times its squared distance to the common fixed space. We prove this in §3.5.
2. **Internality.** In a tracial matrix ultraproduct, a finite tuple with this gap in the conjugation representation has an internal relative commutant. This is the theorem of Alekseev, Liu and Thom ALT, source lines 166–191. Internal means that one can choose a unital matrix subalgebra at each coordinate and obtain the entire commutant by taking bounded sequences in those subalgebras.

Apply the first fact to conjugation on \(L^2(M)\). The projection onto fixed vectors restricts on \(M\) to the trace-preserving expectation onto the commutant. For instance, the nearest point to zero in the closed convex hull of the conjugates of a bounded element is fixed and still bounded, and has the same inner products with all fixed vectors. This gives exactly the hypothesis in the second fact, up to the harmless normalization by four times the length of the tuple.

Thus **both** \(A\) and \(B\) are internal. The comparison in §3.4 gives \(UAU^*=A\) for every \(U\in S\). Taking \(U=t^{-1}\) and using \(z\in A\) finishes (1) in \(M\). This contradicts our choice of subsequence. \(\square\)

The finite proof uses the following stronger interface. A rectangular state is a complex matrix \(T\) of ordinary Frobenius norm one. In the [41-row list](../data/crown_core.tsv), the first entry of each row is a bit \(f\), and the remaining signed indices spell a word \(w\), with negative indices denoting inverses. Indexing starts at one. There are 27 unitary letters on each side.

**Finite obstruction.** At the tolerance in the last part of the table in §5.5, there are no such \(T\) and unitary lists \(U,V\) for which
\[
 \|U_iT-TV_i\|_{\rm F}\le\theta\quad\text{for every }i,\qquad
 \|(w(U)-(-1)^f I)T\|_{\rm F}\le\theta\quad\text{for every row}.      \tag{5}
\]
This is [`Hinge.Flux.no`](../Connes/HingeFlux.lean). The precise predicate is [`Crown.Witness`](../Connes/CrownWitness.lean). The proof of (4) explains the obstruction. Taking an ultralimit by itself gives no value of \(\theta\). The finite obstruction is proved in Lean only (Appendix A).

### 3.4. What replaces dimension?

The following proof of the comparison used above can be skipped on a first reading. It is the block calculation of [NORMALIZATION, §§1–3](../notes/NORMALIZATION.md). It explains why we asked for *two* spectral gaps.

**Comparison lemma.** Suppose \(A,B\) are internal unital star subalgebras of \(M\), \(B=S'\cap M\subseteq A\) for a finite set of unitaries \(S\), and \(UAU^*\subseteq A\) for each \(U\in S\). Then all these inclusions are equalities.

**Proof.** Work coordinate by coordinate, suppressing the index. Write \(o(1)\) for a quantity vanishing along the ultrafilter. Denote the coordinate algebras by the same letters. We have three rules.

* Every contraction of \(B\) is within \(o(1)\) of \(A\) in 2-norm.
* Each \(U\) carries the unit ball of \(A\) within \(o(1)\) of \(A\) by conjugation.
* A bounded sequence commuting with every \(U\) up to \(o(1)\) lies within \(o(1)\) of \(B\).

These statements are uniform where a whole ball is mentioned. A sequence of exceptions would contradict the corresponding assertion in the quotient. Distance to an internal algebra is tested by its coordinate trace-preserving expectations. We can even take lifts \(U\) commuting exactly with the coordinate \(B\). Average any unitary lifts over conjugation by its unitary group. They change by \(o(1)\), by the same uniformity argument. Extend the polar part of each average to a unitary in \(B'\), changing it by \(o(1)\) again. This last step follows by replacing its singular values by one. We do **not** require coordinate inclusions \(B\subseteq A\).

**Look at one block going into another.** Write
\[
 A=\bigoplus_i(M_{a_i}\otimes I_{b_i}),\qquad
 z_i=\text{unit of block }i,\qquad \xi_i=\log(a_i/b_i).
\]
For a unitary \(V\), let \(P_{ij}=\|z_jVz_i\|_2^2\). Think of this as mass going from \(i\) to \(j\). Row and column marginals coincide. How much of the conjugated algebra makes this trip? For a Haar unitary \(a\) of \(A\) put
\[
 F_{ij}(V)=\mathbb E\|E_{A_j}(Vz_i aV^*)\|_2^2,\qquad
 D(V)=\mathbb E\,\operatorname{dist}_2(VaV^*,A)^2 .
\]
Independent scalar phases kill all cross terms, so \(D(V)=\sum(P_{ij}-F_{ij})\). Compression on both sides and contractivity give \(F_{ij}\le P_{ij}\). The useful identity is
\[
                     F_{ji}(V^*)=e^{\xi_i-\xi_j}F_{ij}(V).             \tag{6}
\]
Indeed, use the ordinary Frobenius orthonormal basis \(E_{kl}\otimes I_{b_i}/\sqrt{b_i}\) on the source block. Haar matrix entries have covariance \(1/a_i\) times the identity. Thus \(F_{ij}\) is \(b_i/(n a_i)\) times the sum of squared matrix entries of the linear map \(E_{A_j}\operatorname{Ad}(V)|_{A_i}\). Reversing the trip takes the adjoint of this map. Only its prefactor changes.

Let \(g_+(s)=(1-e^{-s})_+\). Since the reverse retained mass also fits inside the transported mass, (6) gives
\[
 \sum P_{ij}g_+(\xi_i-\xi_j)\le D(V),\qquad
 D(V^*)\le D(V)+\sum P_{ij}g_+(\xi_j-\xi_i).                           \tag{7}
\]
So a small forward error rules out large *decreases* of \(\xi\) on appreciable mass. Why not use equality of the marginals to conclude that increases are small too? A long staircase can climb one step at a time, then drop back to the bottom in a single jump. The function \(g_+\) charges at most one for that jump, however tall the staircase.

**Find a local ground level.** Let \(f_k\) be the minimal central projections of \(B\). Use any \(V\) from \(S\), the identity, or the unitary group of \(B\). Each commutes with the \(f_k\). Randomize the starting phase on every such block by \(W=\sum_k\varepsilon_k f_k\), with independent uniform signs. The first two rules imply \(D(VW)=o(1)\) uniformly. To see this, replace \(W\) by its expectation into \(A\) on both sides of a contraction. For \(V\in B\) apply the first rule directly to \(VW\).

Averaging the first inequality in (7) gives
\[
 \sum_{ijk}p_{ij,k}g_+(\xi_i-\xi_j)=o(1),\qquad
 p_{ij,k}=\|z_jV f_kz_i\|_2^2 .
\]
Both marginals at fixed \(k\) are \(m_{ik}=\operatorname{tr}_n(z_i f_k)\), independent of \(V\). The random signs are important because the two central partitions need not commute.

For each \(k\), take a weighted median \(c_k\) of the \(\xi_i\) with weights \(m_{ik}\). Clip \(\xi_i-c_k\) to \([-1,1]\), calling the result \(h_{ik}\), and put \(H_k=\sum_i h_{ik}z_i\). The positive part of \(h_{ik}-h_{jk}\) is bounded by a universal multiple of \(g_+(\xi_i-\xi_j)\). Now equality of marginals works. The two signs of the difference have equal mean, and the difference is bounded. Consequently
\[
 \sum_k\|[V f_k,H_k]\|_2^2
       =\sum_{ijk}p_{ij,k}|h_{ik}-h_{jk}|^2=o(1).
\]
The single contraction \(Y=\sum_k f_kH_k f_k\) therefore almost commutes with every \(V\) under consideration. Taking \(V\in S\) puts \(Y\) close to \(B\) by the third rule. Taking all unitaries of \(B\) and averaging its expectation into \(B\) puts \(Y\) close to the center of \(B\), say to \(\sum_k\mu_k f_k\) with real \(\mu_k\).

Taking \(V=1\) controls the off-block terms as well. Indeed
\[
 \sum_{ik}m_{ik}|h_{ik}-\mu_k|^2
 =\sum_k\|(1-f_k)H_k f_k\|_2^2+
              \|Y-\textstyle\sum_k\mu_k f_k\|_2^2=o(1).
\]
On at least half of each block the median makes \(h_{ik}\) have weak sign opposite to \(\mu_k\). Hence \(\sum m_{ik}\mu_k^2=o(1)\), and \(\sum m_{ik}h_{ik}^2=o(1)\).

Finally \(g_+(\xi_j-\xi_i)\le |h_{ik}|+|h_{jk}|\). Apply Cauchy–Schwarz with the two marginals and average the second inequality of (7) for \(UW\). For some signs \(D((UW)^*)=o(1)\). Undo \(W\) using the first rule, obtaining \(D(U^*)=o(1)\). To pass from a mean to every unitary \(a\in A\), write \(a=(ab)b^*\) with \(b\) Haar. Replace each conjugated factor by its contractive expectation. The mean of the two errors is at most \(2\sqrt{D(U^*)}\). As every matrix contraction in a unital finite-dimensional star algebra is an average of two unitaries there, we have \(U^*AU\subseteq A\) in the quotient. This proves the comparison. \(\square\)

### 3.5. Where the two gaps come from

**Five generators.** Why the prime 19? Five generators give four partners per generator. We want \(4/\sqrt p<1\). Nineteen clears that threshold and lets us test the power with the short chain \(3,6,18,19\). We need no minimality here.

Every generator of \(H\) has order dividing 19. Any two have a commutator central *within that pair*. For \(a,b,c\) this follows by rotating \([a,b]\) with \(y\). Rotate by \(r\) for the pairs meeting \(a\) or \(b\) and one of \(c,d,e\). Finally \(c,d,e\) commute in pairs by rotation of \([c,d]=1\).

For one pair \(s,h\), decompose by eigenvalue of the central commutator, whose nineteenth power is one. In the trivial part the two cyclic averaging projections commute. Otherwise \(sh=\zeta hs\) for a primitive nineteenth root of unity. If \(s\xi=\xi\), the nineteen vectors \(h^k\xi\) are orthogonal because their \(s\)-eigenvalues differ. Their average has norm \(\|\xi\|/\sqrt{19}\). So the cosine between the fixed spaces is at most \(1/\sqrt{19}\) on this part.

Write \(P_i\) for cyclic averaging and \(Q_i=I-P_i\). The cosine bound gives \(\|P_i+P_j\|\le1+1/\sqrt{19}\) on the nontrivial part, by expanding \(\|P_i x+P_j x\|^2\). On the commuting part the sum of the \(Q\)'s has spectrum in \(\{0,1,2\}\). Combining the parts,
\[
             (Q_i+Q_j)^2\ge (1-1/\sqrt{19})(Q_i+Q_j).
\]
Put \(D_H=\sum_{i=1}^5 Q_i\). The sum of the ten left sides is \(D_H^2+3D_H\). Hence
\[
                   D_H^2\ge(1-4/\sqrt{19})D_H .
\]
Here and below the kernel is the common fixed space, since \(\langle D_H\xi,\xi\rangle=\sum_i\|Q_i\xi\|^2\). The spectral theorem gives a gap off it. To replace cyclic averages by generators use \(\|s^k x-x\|\le k\|sx-x\|\).

**Six shears.** Label the six positions \(12,23,31,13,21,32\) by \(t,u,v,p,q,[v,t]\), respectively. For any distinct \(i,j,k\) let \(x=s_{ij},\,y'=s_{jk},\,w=s_{ik}\). The presentation gives
\[
                   [x,y']=w,\qquad [x,w]=[y',w]=1 .
\]
Three triples come by rotating the definition of \(p\) and its two centralities. For the other three rotate \([q,p]=u\), using the centralities already obtained. Thus even in an arbitrary representation we can use the following exact certificate, with \(\Delta=\sum_{i\ne j}(2I-s_{ij}-s_{ij}^*)\).
\[
 \Delta^2-\frac{269}{1000}\Delta
      =\frac1{2\,000\,000}\sum_{\alpha,\beta=1}^{120}
        G_{\alpha\beta}(w_\alpha-I)^*(w_\beta-I)\ \ge0 .               \tag{8}
\]
Here the \(w_\alpha\) are words of length at most two. The [integer matrix](../data/root269.tsv) and [ordering of the words](../notes/KAZHDAN.md#reading-the-certificate) specify the calculation. In the certificate file the positive letters are numbered in the order \(12,13,21,23,31,32\). Negative numbers mean inverses. The significance of its shape is that any vector may be inserted into both sides. The right side is a positive quadratic form in the vectors \((w_\alpha-I)\xi\). The left side gives a gap because the kernel of \(\Delta\) is precisely the common fixed space.

There are two finite checks behind (8). Expand the products, use free cancellations and the displayed triple laws to identify words, then collect coefficients of identical words. Every coefficient of the difference is zero. In the [Lean certificate](../notes/RootSOS/REPORT.md) the equalities come with paths of relator insertions. Within each class the coefficients are consecutive differences of integers around cycles. They therefore sum to zero without any assumption about a word-problem algorithm. For positivity an integer matrix \(R\) satisfies
\[
 |(RR^{\mathsf T}+120\cdot 2^{26}I-2^{28}G)_{ij}|\le 2^{26}.
\]
An entrywise error of this size has operator norm at most \(120\cdot2^{26}\), covered by the diagonal term. This proves positivity by integer arithmetic. The [separate calculation](../data/root_check.py) checks the identity by collection and positivity by fraction-free elimination. Finding the matrix numerically is harmless once these identities have been checked.

**Putting the two lists together.** The three reverse shears are commutators of forward ones. The inequality \(\|[s,h]\xi-\xi\|\le2(\|s\xi-\xi\|+\|h\xi-\xi\|)\) transfers a positive gap to \(t,u,v\). Adjoin \(r\), which has finite order and normalizes the shear group. Then adjoin \(H\). There is one small issue here. Two groups separately having a gap does not in general give their union a gap.

The saving observation works at both steps. Suppose \(L\) is generated as a group by elements \(s\) with \(sHs^{-1}\subseteq H\). If \(\xi\) is \(L\)-fixed, let \(\eta\) be its nearest \(H\)-fixed vector. Then \(s^{-1}\eta\) is also \(H\)-fixed and equally near \(\xi\). By uniqueness it equals \(\eta\). Thus the \(H\)-fixed projection preserves the \(L\)-fixed subspace and, being self-adjoint, commutes with its projection. Now
\[
              I-P_HP_L\le (I-P_H)+(I-P_L).
\]
The smaller of the two gaps works on the concatenated lists. Apply this first with the shear group in the role of \(H\) and the cyclic rotation group in the role of \(L\). Apply it again with the actual \(H\) and with \(L=\langle r,t,u,v\rangle\). This proves the second gap needed in §3.3.

## 4. The game

There are three appearances of a magic square in this construction. One is part of a table for testing group products. Two more let us ask for entries of that table. A reader who wants to play the game first can take the table in §4.2 as given and go straight to §4.3.

### 4.1. How to ask about a unitary with four answers

A unitary can have arbitrarily many eigenvalues. Asking the players to report an eigenvalue would make for a very inconvenient game. Here is a more economical question. On two copies of the space, measure the sign of
\[
                       \begin{pmatrix}0&U\\ U^*&0\end{pmatrix}.
\]
This is a self-adjoint involution for *every* unitary \(U\). Better yet, consecutive off-diagonal entries multiply. This is how a test with finitely many answers can see a product of arbitrary unitaries.

Use four coordinates, in Gray order \(00,01,11,10\), numbered \(0,1,2,3\). Their six edges split into three matchings.
\[
\begin{array}{c|ccc}
 \text{matching} &0&1&2\\ \hline
 \text{edges}&01,\ 23&12,\ 03&02,\ 13\\
 \text{sign of the answer}&s&t'&s t'
\end{array}
\]
Each player has four possible answers. Alice gives a pair of signs \(s,t'\), which also specifies their product. Bob chooses an edge of a prescribed matching and one sign. We call his question a *box*. Each edge \(ij\) of the box carries an oriented unitary \(U_{ij}\), with \(U_{ji}=U_{ij}^*\). The two projections on that edge are
\[
 \tfrac12\big((E_{ii}+E_{jj})\otimes I
          \ \pm E_{ij}\otimes U_{ij}\ \pm E_{ji}\otimes U_{ij}^*\big),   \tag{9}
\]
using the same sign twice. Together the four projections of a box sum to the identity.

Alice's question is a small graph on the four vertices, called a *gate*. Its records say which box edge to use, and with which sign \((-1)^{f_{ij}}\). If Bob chose such an edge, compare his sign with the indicated matching sign of Alice multiplied by \((-1)^{f_{ij}}\). An edge not specified by that gate puts no constraint on the sign.

Why should these questions see a relation? Suppose the signed edge labels can be written
\[
                         (-1)^{f_{ij}}U_{ij}=V_iV_j^* .
\]
They can be so written precisely when the signed product around every closed walk of the gate is the identity. Choose a base vertex in each component, extend along a tree and check the remaining edges. For example the triangle with labels \(U,V,W^*\) asks for \(UV=W\). A minus on one edge asks for \(UV=-W\).

For the commuting strategy use the ranges of the four isometric columns
\[
                          \tfrac12(V_0,sV_1,st'V_2,t'V_3)^{\mathsf T}.
\]
They are a diagonal unitary times a Hadamard basis. On any edge their two entries have exactly the relative sign tested by (9). Hence projection onto the forbidden sign gives zero. The local probability rule is equally simple. With the normalized trace \(\tau\) on the four-by-four amplification of the negative summand, let Alice act on the left and Bob on the right of \(L^2(\tau)\), starting at the identity. A pair of projections has probability \(\tau(PQ)\).

One ingredient is still missing. What ties the meaning of “coordinate 0” in one box to the same coordinate in another? Put an ordinary Mermin–Peres square at the start of the table. Its first row names a coordinate. Whenever Alice gets this row and Bob gets a box, the edge he reports must contain that coordinate. The next row flips the two coordinate bits. More explicitly, let \(A,B\) read the first and second bits as signs and let \(C,D\) flip the second and first bits. Use
\[
                 \begin{pmatrix}
                    A & B & AB\\
                    C & D & CD\\
                    AC & BD & (AC)(BD)
                 \end{pmatrix}.                                       \tag{10}
\]
The entries commute on each line. Each row product is \(I\), and the three column products are \(I,I,-I\). Indeed \(C\) anticommutes with \(B\) and \(D\) with \(A\). This realizes the three identity boxes and provides a way of carrying a vector from one coordinate to another. We will need that second use when the players are trying to fool us.

### 4.2. Which products? The old table

For the rest of the proof, **the old table** means the [41 by 41 table](../data/Weft/routes/braid41e.tsv). A line \(i,j,m\) of that file tests pair \(i-1,j-1\). The hexadecimal integer \(m\) accepts the answer pair \(a,b\) if its bit \(4a+b\), counted from the least significant bit starting at zero, is one. All unlisted pairs pass. There are 164 listed pairs. The table can be used directly without reproducing the search that found it.

It is worth seeing how much algebra is hidden in this small file. The following diagram reads from the equations down to the table for the perfect strategy, and from the table back up for a finite competitor.

```text
              crown, with the two marked switches
                              ↕
                27 names and 41 short words
                              ↕   auxiliary letters and block matrices
            20 names, 29 cycles and two diagonals
                              ↕   four-coordinate tests
             51 rows, 31 columns, 165 tested pairs
                              ↕   move ten two-bit questions
             41 rows, 41 columns, 164 tested pairs
```

Read the downward arrows starting from the **particular** model of §3.2. The upward arrows work for **any** sufficiently good finite strategy. Both directions can change the space on which the letters act.

**Shortening the words.** The [41 words](../data/crown_core.tsv) name intermediate products instead of spelling them out repeatedly. For example, the power rows introduce \(i=a^3,\ k=i^2\) and require \(k^3a=1\). The move row uses \(h=[c,a]\), \(j=[b,d]\), \(w=jh\) and \(hj=fw\) with \(f={}^td\). The last three rows give \(\ell={}^tz,\ g={}^d\ell,\ g\ell=-\ell g\). The complete substitutions are in [CROWN, §4](../notes/CROWN.md). This is the list used in (5).

There is a further saving in the actual board. A square can impose both its boundary relation and, when a diagonal is present, a triangle relation. Also one can trade a relation for a symmetry. For example, the [selected list](../data/Braid/chosen.choice) has a turn \(S\) with \(S^2=r\) and \({}^Sa=b\). The power conditions make \(r\) commute with \(a\). Thus \({}^Sb=a\) and \({}^rb=b\), saving an independent test. In the file, uppercase letters denote inverses, the turn is called `q`, and a colon introduces the diagonal name. Local names in this list differ from those in §3. The authoritative equations are [the 31 fields of `Braid.Rows`](../Connes/Braid/Program.lean#L122).

Can we add that symmetry to the perfect strategy? Use two coordinates. The first is the signed model of §3.2. In the second take the swapped fixed roots, the same lattice rotation, the inverse-transpose shear and the signed component rotation \((f_1,f_2,f_3)\mapsto(f_2,-f_3,-f_1)\). The latter cubes to the identity. Only the first coordinate has the switch. Realize a pair \((g,h)\) by the permutation \(x\mapsto gxh^{-1}\) on the underlying group. Inversion interchanges the two actions. Compose inversion with the pair \((r^{-1},r^{-1})\). Its square is the pair \((r,r)\), and it induces the required exchange of the fixed roots. Translation by the original central sign survives and commutes with inversion. The [dual calculation](../Connes/Braid/Dual.lean), [pair](../Connes/Braid/Model.lean) and [substitutions](../Connes/Braid/Assemble.lean) check the other relations, including the sign. Apply the negative-summand argument to this enlarged group. The [gate potentials](../Connes/Braid/FramePerfect.lean) verify the hypotheses for the measurements (9) on every specified edge.

In the return direction the [word calculations](../Connes/Braid/Vector.lean) recover a list of auxiliary tests. Two devices are particularly useful. An off-diagonal reflection with entries \(z,z^{-1}\) makes an involution on two copies. A cyclic shift on three copies with entries \(y,y,zy^{-2}\) restores the cube relation when \(y,z\) commute. The extra tests ensure the rotated conjugations agree as well. The [two-block](../Connes/Arch/Reflect.lean) and [three-block](../Connes/Narrow/Lamp.lean) proofs check this on the state, so they also apply at small nonzero error. They explain why one recovers (5) on six copies of a state. Nothing in (5) limits the dimension.

**Balancing the table.** Ten of the original Alice questions use only two matching signs. Each sign also occurs on a retained row with the same box data. Let Bob report the two signs of the deleted row, and check each against its retained occurrence on Alice's side. Two distinct signs of \(s,t',st'\) determine the answer. The [list of ten moves](../Connes/Weft/Equal.lean) specifies both representatives in each case. In the trace strategy Bob now acts on the right with that row measurement. The repeated sign agrees on the state. In the reverse direction Bob's single joint report is precisely what lets Alice read the two possibly noncommuting signs in succession. We justify this in §5.3.

### 4.3. The referee's instructions

Number the questions, digits, sites and slots from zero. For a digit \(a=2h+l\), define
\[
                         s(a)=(h,l,h\oplus l).
\]
An Alice line \(x\) with digit \(a\) and a Bob line \(y\) with digit \(b\) **match** when
\[
                 s(a)_y\oplus s(b)_x=[x=y=2].                          \tag{11}
\]
The brackets on the right mean one if both indices are 2, zero otherwise. Here 0 stands for sign \(+1\) and 1 for \(-1\). Thus (11) is (10) in bit notation. The exceptional bit is Bob's parity correction in the last column.

The referee sends independent uniform \(x,y\in\{0,1,2\}\). Decode the two replies as shown below. The vertical arrows are computations on the same side. The horizontal lines are tests performed by the referee.

```text
         Alice                                      Bob
      question x                                 question y
           │                                          │
     first digit a ─────── square (11) ──────── first digit b
           │                                          │
      site u = 4x+a                              site v = 4y+b
           │                                          │
     inner row R[u]                             inner column C[v]
           │                                          │
    second digit i ─────── square (11) ─────── second digit j
           │                                          │
      slot 4u+i                                  slot 4v+j
           │                                          │
      old row X ────── test on last digits ───── old column Y
```

The first digit and physical question determine the inner line numbers \(R,C\) according to this table.

| Physical question | Alice, for first digits 0,1,2,3 | Bob, for first digits 0,1,2,3 |
|---|---|---|
| 0 | 0 0 0 0 | 2 1 2 0 |
| 1 | 2 2 1 2 | 0 1 1 0 |
| 2 | 2 1 1 1 | 2 0 1 2 |

Here is the entire assignment of old questions. Each group of four entries fixes the first digit. Inside the group the second digit runs from 0 to 3. A dot means empty. \(M\) is the mirror of Alice's row 0.

```text
           first digit 0     first digit 1     first digit 2     first digit 3
 Alice 0    30 10  8 17       . 27 34 19       25 38 37  0       11 15  0 18
 Alice 1    22 33 29 23       3  .  1  4       36 21 13  0        7  0 16 39
 Alice 2     . 32 28  5      12 20  0 24       40  6 31 35       14  9  2 26

 Bob   0     . 28 36 30       . 11 20 26       19 34  8  0        7 12 27  M
 Bob   1     . 10 29 24       1 17 22 31       23 37 21 13        . 33  6 38
 Bob   2     5 35  3 14      32  2 40 39        . 18 16 25        .  9  4 15
```

Both squares must match. Then apply exactly one of the following rules.

* If either slot is empty, accept.
* At \(M\), require equal last digits if Alice's old row is 0. Otherwise accept.
* At an ordinary occupied pair use the mask of §4.2 on the two last digits, accepting by default for an unlisted pair.

To number the replies, scan the sixteen slots of the physical question from left to right, starting the count at zero. Allocate four consecutive labels to an occupied slot, one for each last digit in order. Allocate just one label to an empty slot. Thus Alice uses \(15\cdot4+1=61\) labels. Bob uses \(14\cdot4+2=58\). These instructions and the [164 masks](../data/Weft/routes/braid41e.tsv) specify every entry of the game.

**One play.** Let \(x=y=0\). Alice gives first and second digits \(3,2\), Bob gives \(2,3\). The two first digits both have high bit one. The inner lines are 0 and 2. The parity of 2 and the high bit of 3 are both one. Both squares match. We are at slots 14 and 11, hence old row 0 and old column 0. The first mask in the file is `cc33`. It asks for equality of the high bits of the two last digits. In this play the referee has elicited a particular test of the old table using only two zeroes as questions.

### 4.4. Can the players choose which tests to avoid?

If the digits were free choices, they could. The proof uses two properties of the assignment.

Say that two **sites** are adjacent when their first digits match by (11). Two **slots** are reachable together when their sites are adjacent and their second digits match for the specified inner lines. This is a definition about the table, independent of any strategy.

**Coverage.** Every listed old pair has a reachable pair of slots. Row 0 needs special treatment. It has 31 neighbors, whereas a slot can reach only 12 opposite slots, six choices of outer site and two inner digits per site. Its five copies are in slots \(11,14,27,29,38\). All five reach \(M\), in slot 15. Thus a player cannot use an unrelated meaning for row 0 on each of its five occurrences without failing an equality check. Designate slot 11 as the main occurrence.

**Connectivity.** Choose sites \(0,6,4\) as representatives of inner rows \(0,1,2\), and sites \(3,1,2\) as representatives of inner columns \(0,1,2\). For any Alice site and any representative Bob site there is a three-edge path of adjacent sites
\[
                    u\ \longleftrightarrow\ b'\
                    \longleftrightarrow\ a'\
                    \longleftrightarrow\ v
\]
with \(R[a']=R[u]\) and \(C[b']=C[v]\). The same holds when Alice's site is representative and Bob's is arbitrary. Vertices may repeat. All three edges compare the **same inner bit**.

These are short finite checks. To check coverage, look up the two slots and apply (11) twice, trying the five positions for row 0. To check connectivity, for each of the 36 pairs in each direction try the listed intermediate sites in [the path table](../Connes/DoubleData.lean). [DoubleFirst](../Connes/DoubleFirst.lean) verifies both checks against the actual old board. Connectivity is what will let us use a *single* inner square despite the fact that only some outer pairs can occur.

### 4.5. Why the commuting players win

Use three independent factors. On the first, play (10). On the second, play (10) again, using the locally specified inner lines. On the third, use the trace strategy for the old table. For \(M\), Bob measures the right copy of row 0. Its unequal outcomes against row 0 have probability zero by orthogonality.

There is no exchange of messages between steps. For a fixed question a player's measurement is the family of tensor products of the successive projections, each later projection indexed by the earlier local outcomes. Summing first over the last outcome, then backwards, gives the identity. Opposite players' projections commute on every factor. A losing string has a zero factor in its probability, either at a mismatched square or at the old test. Combining labels at the empty slots preserves this fact. This proves \(\omega_{\rm qc}(D)=1\).

**Remark (what the players share).** Let \(\Gamma\) be the enlarged group of §4.2, or its subgroup generated by the elements that the measurements use, which contains \(J\) by (3). Either is infinite, since otherwise the strategy below would be finite-dimensional. The first two factors use only two maximally entangled pairs of four-level systems. The third uses one more such pair and the space \(\ell^2(\Gamma)\), in the state \((\delta_1-\delta_J)/\sqrt2\). On \(\ell^2(\Gamma)\) Alice's operators act by left multiplications and Bob's by right multiplications, each controlled by that player's own four-level system. So the perfect strategy uses six ebits and one copy of \(\ell^2(\Gamma)\).

One may read \(\ell^2(\Gamma)\) as the state space of a single link of a lattice gauge theory with discrete gauge group \(\Gamma\), with the two multiplications as gauge transformations at its two ends. In this reading the link cannot be cut. If it were replaced by a tensor product of two spaces, one for each player and possibly infinite-dimensional, the theorem of §2 would bound the winning probability away from one, since the correlations obtained in this way are limits of finite-dimensional ones. Nor can a vertex be inserted in the middle and gauge invariance imposed there: a function on \(\Gamma\times\Gamma\) invariant under \((g,h)\mapsto(gk^{-1},kh)\) is constant on infinite orbits, so no nonzero one is square-summable. That Alice acts only at one end is therefore an assumption of the model. This remark is an interpretation and is not formalized.

## 5. Reading a nearly perfect strategy

### 5.1. Keeping track of amplitudes

Allow a finite competitor arbitrary local dimensions, an arbitrary shared state and general measurements. Purify the state, giving the purifying register to one party, and dilate all local measurements on common enlarged spaces. For the latter, the isometry for a measurement with effects \(D_a\) is \(\xi\mapsto\sum_a\sqrt{D_a}\xi\otimes |a\rangle\). Extend each isometry from the same input subspace to a unitary in a common enlargement. Measuring the added register after that unitary realizes the given effects. This preserves all joint probabilities.

Write the resulting vector as its coefficient matrix \(T\). Then \(\|T\|_{\rm F}=1\). Alice acts on the left. Bob acts on the right with his matrices already transposed. A joint event with projections \(P,Q\) has probability \(\|PTQ\|_{\rm F}^2\). This convention remembers that Bob's ordinary operator products are reversed under transposition.

Suppose the loss is \(\lambda\). If *every* pair in a Cartesian product of two sets of replies loses at a particular question pair, its total probability there is at most \(9\lambda\). Summing the corresponding local projections, the joint amplitude is at most \(3\sqrt\lambda\). This applies just as well to “the two bits disagree in this direction” as to two singleton replies. We never have to sum a bound over the answer alphabet.

**Error bookkeeping lemma (transport to one state).** Use \(\simeq_e\) for Frobenius distance at most \(e\). Suppose we have one nonzero matrix \(S\), unitaries \(L_u,R_v\) depending only on the indicated local index, and scalars \(\alpha_{uv}\) such that, for all required pairs,
\[
               L_u S R_v \simeq_e \alpha_{uv}P_u T Q_v .
\]
Let \(A,B\) be event projections on the respective sides. If
\(\|A P_u T Q_v B\|_{\rm F}\le z_0\), then on the **one** state \(\widehat S=S/\|S\|_{\rm F}\),
\[
 \left\|(L_u^* A L_u)\widehat S(R_v B R_v^*)\right\|_{\rm F}
       \le {e+|\alpha_{uv}|z_0\over\|S\|_{\rm F}} .                    \tag{12}
\]
Errors can be added along a path of replacements. To move a replacement past a unitary suffix \(X\), use a mirror \(Y\) on the other side. For contractions \(A_1,A_2\),
\[
 \|(A_1-A_2)XT\|_{\rm F}
 \le\|(A_1-A_2)T\|_{\rm F}+2\|XT-TY\|_{\rm F}.                        \tag{13}
\]

**Proof.** Multiply the first comparison by \(A,B\) and use contractivity. Remove the outside unitaries by norm invariance and divide by \(\|S\|_{\rm F}\). For (13) insert and subtract \((A_1-A_2)TY\). The same argument on the other side holds by taking adjoints. \(\square\)

The order of the quantifiers in (12) is everything. A different \(S\) for each pair, or even a left unitary depending on Bob's reply, would give no strategy for the old table. Only the scalar is allowed to depend on the pair.

### 5.2. Why the square supplies the transport

Here are the details behind the use of rigidity. We need one consequence of the square, so we can avoid classifying all its representations. Let \(P_{xa},Q_{yb}\) be the four-outcome line projections. A *square tolerance* \(\epsilon\) bounds the amplitude of each mismatched cell multiplied by the trial factor in the table below. This convention ensures that the two signs at any intersection agree on the state to error at most \(\epsilon\). Indeed their difference is the sum of the joint projections with coefficients zero or \(\pm2\).

**Square transport.** Set \(S=P_{00}T\), where the two zeroes mean row zero and answer zero. At sufficiently small square tolerance, \(S\) has norm bounded below. For every matching pair in (11), simultaneously,
\[
 L_{xa} S R_{yb}\ \simeq_{c_{\rm sq}\epsilon}\
             (1+\mathrm i)\sigma_{xa,yb}P_{xa}TQ_{yb},
             \qquad \sigma_{xa,yb}\in\{1,-1\}.                         \tag{14}
\]
In particular this assertion covers all three rows, including the two rows that read superpositions of coordinates. Here and below the numerical bounds are collected in §5.5.

**Derivation.** Give Alice's signs the names in (10), writing \(E,F\) for the first two signs of the last row since we do not yet know they equal \(AC,BD\). Primes denote their Bob mirrors. Move products to Bob using (13). On a column the Bob signs commute and their product is prescribed. It follows on the state that
\[
 AC\simeq CA\simeq E,\qquad BD\simeq DB\simeq F,\qquad
 EF\simeq -(AB)(CD).
\]
For instance \(AC\) moves to the product of the two Bob signs in that column, which equals his third sign. Comparing \(ACBD\) with \(-ABCD\), then cancelling \(A\) on the left and moving the trailing \(D\) through its mirror, gives \(CB\simeq-BC\). Compare \(BDAC\) with \(-BADC\) for \(DA\simeq-AD\). Each omitted error here is bounded by an absolute multiple of \(\epsilon\).

Index first-row coordinates by the Gray order of §4.1. Put \(Z_i=E_iT\) for their projections \(E_i\), and \(F_0,F_1,F_2,F_3=I,C,CD,D\), respectively. Expanding \(E_i\) as a quarter of the signed sum of \(I,A,B,AB\), the commutations just proved give
\[
                  F_j Z_i \simeq Z_{i\oplus j}\,B_j,
\]
where \(B_j\) is the right mirror of \(F_j\) and \(\oplus\) adds the Gray bits. The four \(Z_i\)'s have squared norms summing to one. Their norms differ little, so \(Z_0=S\) is a safe place to normalize. This step is what rules out a vanishingly rare reference branch.

For clarity, here is how the local unitaries are chosen. The elementary polar estimate
\[
              \|(W-U)X\|_{\rm F}\le\|(W^*W-I)X\|_{\rm F}
\]
holds for a square \(W\) and a unitary extension \(U\) of its polar part. Apply \(|s-1|\le|s^2-1|\) to its singular values. There is also a right-handed version.

* On Alice's first row use the shifts \(F_i\). On either other row expand \(P_{xa}\) in that row's four characters. Each nonconstant term sends the origin to a different coordinate, up to the sign prescribed by (10) and the preceding errors. Consequently \(4E_0P_{xa}S\simeq S\). Apply the polar estimate to \(W=2P_{xa}E_0\). It gives \(L_{xa}S\simeq2P_{xa}S\).
* Bob's first bit leaves two possible first-row coordinates \(l,h\). Call the second sign of his column \(B'\). Projecting to the allowed pair and expanding its two sign projections gives
  \(2Z_l Q_{yb}\simeq Z_l+(-1)^{s(b)_1}Z_l B'\).
  A right projection distinguishing \(l\) from \(h\) keeps the first term and removes the second, by the shift formula. Call this projection \(W_{lh}\). The right polar estimate applied to \((1+\mathrm i)W_{lh}Q_{yb}\) at \(Z_l\) now gives a unitary preparing \((1+\mathrm i)Z_lQ_{yb}\). Use the shift from \(S\) to \(Z_l\) to obtain \(S R_{yb}\simeq(1+\mathrm i)F_l Z_lQ_{yb}\). All these choices use only \(y,b\).
* For the first row a matching digit selects either \(l\) or \(h\), joined by the column flip. For either other row its projector sees the two endpoints with the relative sign of the matching cell. Thus the two contributions agree after projection, up to one overall sign. In symbols, for \(x\ne0\) and a matching pair, the two expansions give
  \[
    P_{xa}Z_lQ_{yb}\simeq P_{xa}Z_hQ_{yb},\qquad
    P_{xa}TQ_{yb}\simeq 2P_{xa}Z_lQ_{yb}.
  \]
  The first comparison uses the shift joining \(l\) and \(h\). Its sign on the row and its sign on the column agree precisely by (11), including the parity correction. The second discards the two coordinates excluded by Bob's first bit. This is where the factor two in Alice's preparation goes. This gives (14).

As a check, take zero error. The four origins have equal norm \(1/2\), and \(|1+\mathrm i|=\sqrt2\). Equation (14) gives every matching joint block squared norm \(1/8\). There are eight such blocks at any given pair of questions. Uniformity alone would still allow eight different auxiliary states. The local dependence of \(L_{xa}\) and \(R_{yb}\) is the stronger conclusion we need.

The last sign calculation is the four-term character calculation in [WideCell](../Connes/WideCell.lean) and [WideGate](../Connes/WideGate.lean). The full inequalities, including both polar estimates, are in [WideAlice](../Connes/WideAlice.lean), [WideBob](../Connes/WideBob.lean) and [WideRoute](../Connes/WideRoute.lean). This proof uses the square relations only on the state. It does not replace approximate relations by operator-norm equalities.

### 5.3. The two extractions

**First square.** Coarsen each reply to its first digit. A mismatch forces rejection regardless of the rest. Thus we have a square. For a fixed pair of sites, take \(A,B\) in (12) to be any events on the two remaining digits. The two-digit events intersected with the specified first digits are exactly the events in the original strategy because they are coarsenings of the same local measurement. Whenever those events force failure of the remaining tests, (12) bounds their amplitude on \(\widehat S\). Write \(\eta\) for this new bound. We have one measurement per site on one state, with tests on adjacent sites only.

**Where is the second square?** We have twelve sites on each side and a sparse set of comparisons. In particular it would be unjustified to announce that we already have a second full square.

Write \(T_1=\widehat S\). On an adjacent pair, let \(P,Q\) be projections for the same value of their shared inner bit, including the parity correction. Then
\[
       PT_1-T_1Q=PT_1(I-Q)-(I-P)T_1Q .
\]
Both terms are losing events. Add these comparisons along a three-edge path from §4.4. At its ends we obtain agreement for the same bit. This works in particular for every pair of representatives. Multiplying a bit comparison by opposite, incompatible outcome projections gives the required bound for every mismatched inner cell. The representatives form a full square.

We also need to replace each occurrence of a line by its representative. Two bits determine a line outcome. If its bit projections are \(P_1,P_2\) with remote comparisons \(Q_1,Q_2\) from the two representative columns, then
\[
                  P_1P_2T_1\simeq P_1T_1Q_2\simeq T_1Q_1Q_2.
\]
Every occurrence of that row uses the **same ordered product** on the right. There is no claim that \(Q_1\) and \(Q_2\) commute. For columns use representative rows 0 and 1, where there is no parity correction. Thus in any reachable pair we can replace the joint inner block by the representative block, leaving the two last-digit event projections outside. Apply (12) again. We have obtained a common state \(T_2\) and four-outcome measurements indexed by slots. Write \(\rho\) for the resulting bound on the amplitude of a forbidden product of events.

**Copies of row zero.** For any specified last digit, all five occurrences are compared with the same mirror. Apply the two-off-diagonal-block identity above twice to replace a copy by the main occurrence. Coverage gives the old table on \(T_2\), including all 164 tests.

**Move the ten questions back.** Suppose a deleted row has sign projections \(P,R\) on its two retained representatives. On Bob's new question the corresponding projections \(Q,S'\) commute because they belong to the same measurement. Therefore
\[
 RP T_2\simeq R T_2 Q\simeq T_2 S'Q
           =T_2 Q S'\simeq P T_2 S'\simeq PR T_2 .
\]
Alice may measure the first sign and then the second. The operators \(R_bP_a\) give a measurement since \(\sum_{a,b}P_a R_b P_a=I\). A rejected old event uses one of those signs. Put that sign first, using the displayed comparison when necessary, and apply the bound on the retained representative. Dilate the recovered measurements once more. We now have the original 51-by-31 tests at a controlled tolerance.

### 5.4. From the old table to matrices

There are two distinct changes of viewpoint left. The first recovers the labels in (9), even if a competitor did not use that form for its measurements. The second replaces relations on a vector by relations in normalized matrix norm.

**From projections to letters.** Use the magic frame of the 51-row table, with coordinate vectors \(Z_i\) and shifts \(F_i\) as before. Let \(R\) be a gate sign, including its prescribed reversal, and \(B'\) the sign in a box with selected edge \(ij\). The two tests, for the pair selector and for the sign on that pair, give
\[
                    R(Z_i+Z_j)\simeq (Z_i+Z_j)B'.
\]
For the first comparison, let \(Q\) be the right projection selecting the edge. The coordinate test gives \(TQ\simeq Z_i+Z_j\). On the selected edge, disagreement of the two signs is losing, so \(RTQ\simeq TQB'\). Here \(Q\) and \(B'\) commute because they come from one box measurement.

It is tempting to conclude that \(RZ_i\simeq Z_j B'\). This would be premature. Agreement on a sum says nothing by itself about whether a sign acts diagonally or exchanges the two spaces.

Pick a Bob projection \(P\) on a first-row bit separating \(i\) from \(j\), with \(P\) selecting \(i\). Since \(Z_i\simeq(Z_i+Z_j)P\), we have
\[
                     RZ_i\simeq (Z_i+Z_j)B'P .                         \tag{15}
\]
The right side depends on the box edge, independently of which gate referred to it. Its part in coordinate \(i\) is \(Z_iB'P\). Subtracting the desired term from the proxy makes the two errors visible,
\[
       (Z_i+Z_j)B'P-Z_jB'=Z_iB'P-Z_jB'(I-P).
\]
We must control a diagonal at each endpoint.

How do we control either diagonal? On an identity edge we already know the exchange by the frame. Suppose \(ij\) is such a known edge of a triangle \(ijk\). The product of the three gate signs is prescribed. Applying the product identity at \(Z_i\), and substituting the known exchange, compares \(R_{ik}Z_i\) with \(\pm R_{jk}Z_j B'_{ij}\). The latter lies almost entirely in the \(j,k\) coordinates by (15). Project onto \(i\). We have just bounded one diagonal of \(ik\). Reversing the path bounds a diagonal of \(jk\). For a quadrilateral the same comparison uses a known path of two adjacent edges. Crucially, the second bound on a given edge may come from **another gate**. This is legitimate because the right side of (15) is common to both.

For this board the order of those elementary deductions is [a finite list of paths](../Connes/Braid/FramePaths.lean). Once both directions are available, convert the occurrence into the unitary
\[
                              F_i R_{ij} F_j
\]
at the origin \(Z_0\), with the inverse for the reversed orientation. The two shifts and the exchange give a Bob mirror on that origin. On a closed walk consecutive shifts cancel, and the gate signs multiply to the prescribed sign. An identity edge connects different occurrences of the same letter. Replacing occurrences by chosen representatives costs the sum of the comparison errors and the mirror errors of the suffixes, by (13). This explains the four finite checks [edges](../Connes/Braid/FrameEdges.lean), [exchanges](../Connes/Braid/FrameHits.lean), [links](../Connes/Braid/FrameLinks.lean) and [cycles](../Connes/Braid/FrameCycles.lean).

For example the first certified cycle reads \(X_{10}X_3X_{10}^{-1}X_0^{-1}=1\), with indices starting at zero in the 20-letter list. Its four occurrences are on edges \(12,02,03,13\) of gate 22, directed to make a closed walk. This is what a single product looks like inside the incidence table. The auxiliary substitutions and the two block operations of §4.2 turn these comparisons into (5) after normalizing the enlarged origin. The lower bound on that origin comes from the frame. All estimates so far are linear in the incoming amplitude. In particular a sequence of strategies with loss tending to zero would give (5) with \(\theta\to0\).

**From a common vector to a common matrix corner.** Here is a short way to finish the qualitative proof. It explains why the singular values of \(T\) may be as small as the players like.

Let \(D=(TT^*)^{1/2}\). From \(\|UT-TV\|_{\rm F}\le\theta\) we get \(\|[U,D]\|_{\rm F}\le\sqrt2\,\theta\). Indeed put \(UT\) and \(TV\) in the upper right corners of two self-adjoint block matrices, with their adjoints below and zero diagonal. Taking absolute values brings \(UDU^*,D\) into the top left corners. Absolute value contracts Frobenius distance on self-adjoint matrices. In eigenbases of the two matrices, the squared distance is a sum of squared eigenvalue differences weighted by squared overlaps, and absolute value decreases each difference.

Choose \(P_s=1_{(s,\infty)}(D^2)\). Integrating over \(s\ge0\) simply adds the lengths of finitely many intervals. For any residual \(Z=w(U)-(-1)^f I\),
\[
 \int\operatorname{rank}P_s\,ds=1,\qquad
 \int\|ZP_s\|_{\rm F}^2\,ds=\|ZT\|_{\rm F}^2 .
\]
In a basis diagonalizing \(D\), with diagonal entries \(d_i\),
\[
 \int\|[U,P_s]\|_{\rm F}^2\,ds
 =\sum_{ij}|U_{ij}|^2|d_i^2-d_j^2|
 \le 2\|[U,D]\|_{\rm F}.
\]
For the inequality split the difference of squares and use Cauchy–Schwarz with \(\sum |U_{ij}|^2(d_i+d_j)^2\le4\).

Add these costs over **all** the letters and residuals before choosing \(s\). There is a single nonzero projection \(P\) for which the sum divided by \(\operatorname{rank}P\) tends to zero with \(\theta\). Extend the polar part of \(PUP\) on its range to a unitary \(U_P\) of that corner. Extended by zero outside it,
\[
 \|UP-U_P\|_{\rm F}^2
    =2\sum_i(1-\sigma_i)\le2\sum_i(1-\sigma_i^2)=\|[U,P]\|_{\rm F}^2 ,
\]
where \(\sigma_i\) are the singular values of the compression. The last equality uses unitarity to equate the two off-diagonal squared norms. The same choice works for adjoints. Telescope each word, keeping the already rounded suffix in the corner. Every word error in normalized 2-norm there tends to zero. Substitution of the short definitions gives all the unsigned rows of §3 and (3), contradicting (4).

This already proves a strict gap. Indeed if the supremum were one, we could have chosen the forbidden sequence. It remains to explain the advertised number.

### 5.5. Where the exponent comes from

The last cut in §5.4 is expensive. If a commutator has size \(h\), the integral there bounds the **square** of the new error by a multiple of \(h\). Using that argument at high precision would cost about half our bits. There is a way of getting most of them back. Some of the generators can smooth a projection before we cut it again. Fortunately these are exactly the generators needed at high precision.

To make the division of labor precise, give ourselves six independently chosen unitaries \(a,b,c,r,t,z\) in one positive dimension. Define \(d,e,u,v,p,q,\ell,g\) as before. Forget \(y\). Use normalized Hilbert–Schmidt distance and put the tests in two piles.

* **Fine tests.** Check the orders of \(a,b,c\) and \(r\), the commutations of \(r\) with \(a,b\) and of \(c\) with \(d\), and centrality of the commutator of each pair from \(a,b,c\) within that pair. Include the shear and compression rows of §3.1.
* **Coarse tests.** Check that \(z\) commutes with \(a,b,c,r\), and that \([g,\ell]=-I\).

The precise list is [`Weighted.Six.Inputs`](../Connes/Weighted/Interface.lean). We use two finite estimates. We describe their proofs here to explain why their hypotheses meet. The detailed estimates are imported from the indicated Lean results; this paper does not contain a prose proof of them (Appendix A). They are the substantial extra work behind the **size** of the gap.

**From a state to six matrices** ([`Hinge.extract`](../Connes/HingeExtract.lean), [derivation](../notes/HINGE.md), §§1–6). Start with (5). The initial cut now controls the errors everywhere we will need a relation, including after conjugating the argument. To see why this is possible, write a squared error as \(\operatorname{Tr}(R^*R P)\) on a projection \(P\). A sum of such costs, including costs transported by fixed positive linear maps, is still a positive linear functional of \(P\). Integrating it on the spectral cuts of \(D^2\) evaluates that same functional on \(D^2\). Thus the same choice of cut controls a prescribed list of comparisons.

Smooth the projection by averaging conjugates. One cycle consists of a long lazy walk with the six shears, an average over the rotation, and a long lazy walk with all powers of the five generators of \(H\). The output is still a positive contraction. The point is to make it much more invariant while keeping it close to the starting projection. Cut through the middle of its spectrum. In the estimate for the new squared commutator, the two factors are now the small final displacement and a bound on the distance travelled from the projection. The latter remembers the **previous** error. This gives the improvement of the exponent shown below. The same distance estimate keeps the corner nonzero and controls the coarse tests involving \(z\), which did not participate in the smoothing. Finally take polar parts on this corner.

**From six matrices to a contradiction** ([`Heat.deny`](../Connes/HeatSign.lean) with [`FluxFit`](../Connes/FluxFit/Final.lean), [derivation](../notes/HEAT.md)). Think of the expectations onto the two commutants in §3.3. In finite dimensions an almost representation need not have useful exact commutants. We use finite averages in place of the expectations. For a lazy self-adjoint averaging operator \(M\), put
\[
 E(X)=\langle X,(1-M)X\rangle,\qquad D_M(X)=\|X-MX\|_2^2 .
\]
The certificates behind §3.5 give weak inequalities of the form \(c E(X)\le D_M(X)+q_0^2\) on contractions, where \(q_0\) pays for relation errors. The spectral theorem gives
\[
 E(MX)+D_M(X)+D_M(MX)\le E(X).
\]
Combining the two inequalities at consecutive times forces the energy down geometrically until it is comparable to the error term. To control how far we have moved, use the positive form \(\langle X,(1-M^N)X\rangle\). For even \(N\) this is exactly \(\|X\|_2^2-\|M^{N/2}X\|_2^2\). This telescopes even when summing the lengths of individual steps would be very costly.

One needs both conclusions, small final energy and control of the pairing with the starting point. They are used for both lists and also after padding by identity blocks. Padding preserves the unsigned tests. **The negative test is used on the original space only.** The finite block comparison replaces the exact matching in §3.4 by a matching with controlled discarded trace. Its return estimate on the marked unitary is incompatible with the coarse negative test. The [matching estimates](../notes/FluxFit/README.md) and [final substitution](../Connes/HingeFlux.lean) specify this step independently of the rectangular argument. The matching parameters come from the former and the final heat and cut exponents from the latter. In particular there is no appeal to an unspecified modulus of ALT in the numerical result.

Here is the complete accounting at the interfaces of the proof. Read the last three rows first to see what accuracy the game has to supply. All errors above the line marked *normalize* are amplitudes or multiples of amplitudes. A trial parameter bounds **each** forbidden amplitude times the trial factor. The constants in the middle of the table refer to the operations of §§5.2–5.4.

| Step | Bound or choice |
|---|---|
| Suppose the game loses with probability \(\lambda\) | \(L=293,\ \delta=2^{-L},\ \lambda\le 2^{-(2L+4)}\), so \(3\sqrt\lambda\le\delta\) |
| A square at trial parameter \(\epsilon\) | Trial factor \(32\), require \(256\epsilon\le1\). Shift error \(\le32\epsilon\), origin norm \(\ge3/8\) |
| Preparation and transport (14), (12) | Local errors \(105\epsilon,72\epsilon\). Joint error \(\le c_{\rm sq}\epsilon\) with \(c_{\rm sq}=345\). After division, \((8/3)(345\epsilon+2z_0)\le920\epsilon+6z_0\) |
| Outer square | \(\epsilon=32\delta,\ z_0=\delta\), giving \(\eta=29446\delta\) |
| Inner comparisons | One edge \(2\eta\), a path \(6\eta\), representative trial parameter \(192\eta\). Both square smallness conditions hold |
| Transfer of an outcome | Ordered product \(12\eta\), change of copy on one side \(24\eta\), both sides \(48\eta\) |
| Inner square | \(z_0=49\eta\), giving \(\rho=(920\cdot192+6\cdot49)\eta=176934\eta\) |
| Mirror and old table | Comparison \(2\rho\), change of copy \(4\rho\), forbidden amplitude \(5\rho\). Trial parameter \(h=160\rho=833599770240\delta\le2^{40}\delta\) |
| Undo the ten moves, then read the frame | Trial parameter \(\le2^6h\). Reading constant \(C=2^{28}\). Mirror and word errors at most \(C\cdot2^6h\) and \(2^{10}C\cdot2^6h\) |
| *Normalize* the enlarged origin | Norm \(\ge1/8\), hence \(\theta\le2^{47}h\le2^{-206}\) in (5) |
| Weighted cut | \(m=115,\ \theta\le2^{-(m+91)}\). Walk length \(2^{18}\), nine cycles per cut. Start at \(i=\lfloor m/2\rfloor+40\), replace \(i\) by \(\lfloor(i+m+10)/2\rfloor\) five times to reach \(m+9\). The energy root is measured in units of the initial projection norm |
| Six matrices | Fine tolerance \(2^{-115}\), coarse tolerance \(2^{-15}\) |
| Finite obstruction | Matching exponent \(65\), heat allowance \(50\), so \(m=65+50\). Heat power \(2^{14}\). [`Hinge.Flux.denial`](../Connes/HingeFlux.lean) excludes precisely these six matrices |

Thus a loss as small as the first row would produce the object forbidden by the last row. Equivalently the exponent is
\[
             2\big(\underbrace{206}_{\text{matrix obstruction}}
               +\underbrace{47}_{\text{old table}}
               +\underbrace{40}_{\text{two squares}}\big)+4=590 .
\]
Every finite strategy has loss strictly greater than the stated threshold. Taking a supremum of scores gives the weak inequality in §2. This distinction matters even for a game with a finite list of questions and answers.

### 5.6. Could the referee ask only two questions?

Here is a short way to see why we stopped at three. It is independent of the crown and of the square. Suppose Alice has just two questions, \(0,1\). She could write down in advance her two replies \(a,c\). If, for every \(y\), Bob has a reply compatible with both entries on all tested pairs, we have a perfect deterministic strategy.

Otherwise, for each \(a,c\) fix an obstructing question \(y=y(a,c)\). Every reply \(b\) to it loses with at least one of \((0,a),(1,c)\). Consider commuting strategies with loss tending to zero. Write
\[
 u_a=A_{0a}\psi,\qquad v_c=A_{1c}\psi,\qquad B_b=B_{y b}.
\]
By commutation and \(0\le A_{0a}^2\le A_{0a}\),
\(\|B_b^{1/2}u_a\|^2\le\langle\psi,A_{0a}B_b\psi\rangle\), and similarly for \(v_c\). One of these two squared norms tends to zero for each \(b\), because the offending question pair has fixed positive weight. The other is at most one. But then
\[
 \langle u_a,v_c\rangle
 =\sum_b\langle B_b^{1/2}u_a,B_b^{1/2}v_c\rangle\longrightarrow0.
\]
Summing over \(a,c\) gives the contradiction \(1\to0\). This works even though we changed \(y\) at each summand. Bob's effects always sum to the identity.

Interchange the players for the other bound. A single question can be duplicated. Thus commuting value one in any of these cases already implies a deterministic win. The [finite inequality behind this argument](../notes/Binary/RESULTS.md) even gives a bound in terms of the alphabet and smallest positive weight. For tensor-product strategies and exactly perfect play, that two questions for one player cannot suffice is Theorem 1 of Gisin, Méthot and Scarani. For two answers per player the corresponding implication for finite-dimensional strategies is due to Cleve, Høyer, Toner and Watrous, and Gao–Yu–Zhi (arXiv:2612.09484) attribute its extension to the commuting model to Yu and Zhi. This completes the proof of the theorem, with the proviso of §5.5 that the two quantitative lemmas are proved in Lean only.

## 6. Roads not taken

### 6.1. Why did we need a second commutant?

One might accept ALT in §3.3 and stop halfway. If \(A\) is built out of honest matrix algebras, surely an inclusion \(UAU^*\subseteq A\) must be equality by dimension counting in each coordinate?

Try this [example](../notes/NORMALIZATION.md#L156). Arrange \(n\) sectors around a circle. Each has a basis indexed by strings of \(n\) bits. In sector \(k\), starting at zero, allow diagonal matrices that read just the first \(k\) bits. Take these choices independently in the different sectors. Shift each string to the next sector without changing any bit.

```text
bits visible      0    →    1    →    2    →   ···   →   n−1
                  ↑                                        │
                  └────────── the only bad step ───────────┘
```

In the forward direction every allowed contraction stays allowed except on the last step. Its distance back to the algebra is at most \(1/\sqrt n\). In the reverse direction take the sign of the last visible bit in every nonzero sector. After shifting back, that bit has just become invisible. Conditional expectation kills the sign on \(n-1\) sectors, giving distance at least \(\sqrt{1-1/n}\). Passing to the ultraproduct makes the forward inclusion exact and leaves the reverse inclusion false.

This is the danger in applying the cartoon coordinatewise. A small exception can hide an entire return trip. The second commutant in §3.4 rules out this gradual drift.

### 6.2. Why not stop at a group with no finite representation?

There are two distinct questions one can ask about a game. Can a finite strategy ever win with certainty? Can finite strategies make their loss tend to zero? Slofstra's nonclosure examples separate those questions. For the second question we need to follow the sign through approximations. That is the reason for the long detour between (1) and (4).

Our earlier argument took ALT internality and a normalization result attributed to Thom as inputs. With them, passing to an ultraproduct makes the presentation exact, and the sign disappears. The route is economical for proving that *some* gap exists. It leaves two bills unpaid if one wants a numerical, kernel-checked result. One must justify the structural inputs and one needs estimates that can be read before taking the limit.

There are now two proofs in the files. The structural one proves internality and the normalization implication used here. The quantitative one works with finite averages, cuts and block comparisons. The exponent in the theorem comes from the second proof. Its size gives no reason to think the game is almost winnable at that scale.

### 6.3. Which alphabet should be small?

A natural way to test group equations is to convert them to binary parity constraints. Alice receives an equation and supplies its bits. Bob receives a variable and returns one bit. The common bit must agree. This is a beautiful use of Slofstra's embedding method. When every occurrence of every letter has to be represented, it can be expensive in **questions**.

| Construction | Questions, Alice × Bob | Answers, Alice × Bob | What is counted |
|---|---:|---:|---|
| Gao–Yu–Zhi binary system | 1,417,152 × 1,889,684 | 8 × 2 | 4,251,456 incidences. Four triples per row have legal parity |
| [Earlier seven-letter construction](../notes/SEVEN.md#L103) (notes only; not proved in the accompanying repository) | 967 × 759 | 3 × 2 | 6,429 tested pairs |
| [Clip57](../Connes/Clip57.lean) | 150 × 86 | 3 × 2 | 424 tested pairs |
| Old table of §4.2 | 41 × 41 | 4 × 4 | 164 listed tests |
| \(D\) | 3 × 3 | 61 × 58 | Nine equiprobable pairs |

The [idea of Clip57](../notes/CLIP.md) is easiest to see if one starts with a pair of bits. How can Alice report them with only three answers? On one branch of the first bit she reports the second bit. On the other branch she says “skip”. Bob can check the branch on one question and the conditional bit on another. Overlapping comparisons let us recover the measurements used in the soundness proof. [`Clip57.separation`](../Connes/Clip57.lean) gives commuting value one and finite loss at least \(2^{-1235}\). There are [1,546 accepted tuples](../unbuilt/Clip57Counts.lean); evaluating the game gives the same count. With just two answers on **both** sides, a game of commuting value one already has a deterministic winner [by the implication graph argument](../notes/Binary/RESULTS.md). As recalled in §5.6, that implication is not new. Thus no game with commuting value one and finite-dimensional value below one has two answers for both players, and Clip57 has three and two.

The nested squares spend answers to save questions. They solve a different optimization problem. The point of keeping the intermediate table visible is that one can change the way questions are delivered without changing the algebra tested at the end.

## 7. Lower bounds on the size of a separating game

How small can a game with commuting value one and finite-dimensional value below one be? Section 5.6 shows that each player needs three questions. The accompanying Lean development proves the following further bounds. No prose proofs are given here; the statements are in [Bits.lean](../Connes/LowerBd/Bits.lean) and [Support.lean](../Connes/LowerBd/Support.lean), in namespace `MIPStar.LowerBd`.

Each row holds for every game with commuting value one and finite-dimensional value strictly below one, with any distribution on question pairs. Write \(n_X,n_Y\) for the numbers of questions and \(n_A,n_B\) for the numbers of answers of Alice and Bob, and \(n_E\) for the number of question pairs asked with positive probability.

| Theorem | Statement |
|---|---|
| `three_needs_four` | If a player has at most 3 questions, that player has at least 4 answers. |
| `binary_needs_six` | If a player has at most 2 answers, that player has at least 6 questions. |
| `small_answers_questions` | If both players have at most 3 answers, both have at least 4 questions. |
| `three_two_six` | If the answers are at most 3 × 2, the questions are at least 4 × 6. |
| `total_size` | \(n_Xn_Yn_An_B\ge144\); in fact \(n_Xn_A\ge12\) and \(n_Yn_B\ge12\) (`local_products`). |
| `total_bits` | \(\log_2n_X+\log_2n_Y+\log_2n_A+\log_2n_B\ge\log_2144\approx7.17\). |
| `fixed_bits` | \(\lceil\log_2n_X\rceil+\lceil\log_2n_Y\rceil+\lceil\log_2n_A\rceil+\lceil\log_2n_B\rceil\ge8\). |
| `support_size` | \(n_En_An_B\ge72\). |
| `support_bits` | \(\log_2n_E+\log_2n_A+\log_2n_B\ge\log_272\approx6.17\). |

For comparison, \(D\) has \(3\cdot3\cdot61\cdot58=31{,}842\), about 15.0 bits, and \(C\) has \(150\cdot86\cdot3\cdot2=77{,}400\), about 16.2 bits. The bounds concern games of commuting value exactly one. They say nothing about games in which both values are below one.

**Attribution.** The first row is not new. Zambrini Cruzeiro and Cabello (arXiv:2611.36617, Theorem 1) prove that "[e]very finite-dimensional quantum correlation in the scenario \((3,m,3,n)\), for arbitrary finite \(m,n\), admits a deterministic support assignment", which excludes three questions with three answers; their Appendix D extends this to commuting-operator strategies, and their Appendix C allows one of the three measurements to have arbitrarily many outcomes. `three_needs_four` is a Lean formalization of essentially their result. The proof here works with the strategy vectors directly and yields an explicit bound on the loss (`ternary_gap`), which their statement does not include. That two answers for both players cannot suffice is likewise known (§5.6). We have not made a systematic search of the literature for the other rows and claim no priority for them.

## 8. Constant gap

The gaps of \(D\) and \(C\) are tiny. Ji, Natarajan, Vidick, Wright and Yuen (§12.3, Theorem 12.10) give a game with commuting value one and finite-dimensional value at most \(1/2\), with no stated sizes. How much communication does a constant gap need? The accompanying Lean development proves the following. The theorem with the shortest messages, `half_gap_bytes`, is an existence statement whose witness has no name in Lean. The other theorems about single games concern two specific games defined in Lean, `questions31Game` and `scalePriceGame`, and their existence statements are derived from these definitions. All these constructions are noncomputable: a few components (encodings, enumerations, families of masks or lists, field representations) are selected by classical choice from finite, explicitly described sets. The repository's `docs/GAMES.md` describes the referees of the two named games and lists these choices. No executable referee is provided, and none of the games could be written down. For the named games there are \(2^{31}\) questions per side with answers of more than \(2^{10392}\) bits, and up to \(2^{2060303}\) questions with answers of up to 1,268,503 bits. No proof is given in this paper, and the write-ups from which the formal proofs were developed have not been reviewed.

**Short questions.** `MIPStar.GapFormal.questions31`:

```lean
theorem questions31 :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧
      (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 495/1000
```

There exists a game in which each player receives one of \(2^{31}\) questions, every pair of questions has the same weight (so the two questions are independent and uniform), the commuting value is one and the finite-dimensional value is at most \(0.495\). The witness is `questions31Game`. For the same game, `MIPStar.GapFormal.questions31_answers` adds a bound on the answers:

```lean
theorem questions31_answers :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧ (∀ x y, C.toGame.w x y = 1) ∧
      C.coValue = 1 ∧ C.qValue ≤ 495/1000 ∧
      C.nA ≤ 2^(2^10393-1) ∧ C.nB ≤ 2^(2^10393-1)
```

So each answer has at most \(2^{10393}-1\) bits; the exact length \(L\) satisfies \(2^{10392}<L<2^{10393}\) (`questions31AnswerBits_range`). The answer length is singly exponential and the answer alphabet doubly exponential, in contrast with the two games below, whose answers have at most 841,480 and 1,268,503 bits.

**Short messages.** `MIPStar.GapFormal.HalfGap.half_gap_bytes`:

```lean
theorem half_gap_bytes :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382
```

The next theorem has larger messages but a named witness. `MIPStar.GapFormal.scale_price_bytes`:

```lean
theorem scale_price_bytes :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202
```

Here `messageBits` is \(\lceil\log_2n_X\rceil+\lceil\log_2n_Y\rceil+\lceil\log_2n_A\rceil+\lceil\log_2n_B\rceil\), the length of the two questions and two answers of one play when each is sent as a fixed-length binary string, and `messageBytes` rounds each of the four lengths up to a whole number of bytes. The first theorem says that there is a game with commuting value one and finite-dimensional value below \(1/2\) whose four messages fit in 566,382 bytes. The witness of the second is the named game `scalePriceGame`. Both statements bound the lengths of the messages only. They say nothing about the distribution of the questions, and so nothing about the randomness the referee needs.

**Repetition with correlated questions.** One ingredient is of independent use. Call a game a *comparison game* if for each pair of questions the winning condition has the form \(f_{xy}(a)=g_{xy}(b)\): each player's answer is mapped to a label, depending on both questions, and the players win when the labels agree. Say that the questions have maximal correlation at most \(\rho\) if \(|{\rm E}[f(x)g(y)]|\le\rho\,({\rm E}f^2)^{1/2}({\rm E}g^2)^{1/2}\) for all real functions \(f\) of Alice's question and \(g\) of Bob's question with mean zero. `MIPStar.GapFormal.correlated_power` states: if \(G\) is a comparison game whose questions have maximal correlation at most \(\rho\), where \(0\le\rho<1\), with commuting value one and finite-dimensional value at most \(1-\delta\), where \(\delta\ge0\), then for every \(h\ge1\) the \(2h\)-fold parallel repetition of \(G\) has commuting value one and finite-dimensional value at most
\[
        \exp\Bigl(-\frac{2h\delta}{3\,(1+2/(1-\rho))}\Bigr).
\]

The lower bounds of §7 apply to these games as well. Stronger bounds on the communication, and bounds on the answer lengths of the 31-bit game, have been claimed in unreviewed notes; they are not results of this paper.

## 9. Related work

Statements of priority in this section are the author's assessment, and corrections are welcome.

### 9.1. The separation and explicit witnesses

* **Ji, Natarajan, Vidick, Wright and Yuen**, \(\mathrm{MIP}^*=\mathrm{RE}\) (arXiv:2001.04383). They prove that \(C_{\rm qa}\ne C_{\rm qc}\), which answers Tsirelson's problem in the negative and, through the equivalence due to Fritz, to Junge et al. and to Ozawa, Connes' embedding problem as well. Their §12.3, Theorem 12.10, gives a game with commuting value one and finite-dimensional value at most \(1/2\); the sizes are not stated, and they remark that the proof does not exhibit a commuting strategy of value one. Nothing in the present argument uses that proof.
* **Natarajan and Zhang**, *Quantum free games* (arXiv:2302.04322). Their Theorem 54 compresses the question length of a game to a universal constant, which is not specified. Applying it to the game of the previous item would give a separation with questions of constant length. That is our inference; neither paper states it. We know of no earlier concrete bounds of the kind in §8.
* **Gao, Yu and Zhi**, arXiv:2610.10248. The smallest explicit game with commuting value one and a stated gap that we know of from earlier work: a binary linear system game with 1,417,152 × 1,889,684 questions, 8 × 2 answers and \(2^{-2^{50003}}\le1-\omega_{\rm q}\), formalized in Lean by its authors. They also compute its classical value.
* **Gao, Yu and Zhi**, arXiv:2612.09484. They separate **synchronous** correlations with eight questions and two answers and prove equality of the commuting and approximately finite sets at four questions and two answers. Synchronous means that equal questions must give equal answers. Their separating functional at eight questions need not come from a game of commuting value one. Their result and our three-question theorem fit together without tension: we allow larger answers and require commuting value one. Both parts of their theorem are formalized in Lean 4 by the authors.
* **Wang and Zhi**, arXiv:2610.01536. They exhibit an explicit Hermitian polynomial of degree 72 on six self-adjoint contractions. Its normalized trace on matrices is at least \(3/4\), while their group example has trace \(-1\). Their proof, too, uses a subgroup carried strictly into itself, spectral estimates and a signed obstruction. The six variables there are self-adjoint inputs to a polynomial. The six matrices in §5.5 are unitaries obtained **after** reading a strategy. A trace margin for a polynomial does not by itself specify the distribution of questions or the loss in a game. The work particular to this example is to convey the sign all the way to nine ordinary question pairs.
* **Slofstra; Coladangelo and Stark.** Slofstra separated \(C_{\rm qs}\) from \(C_{\rm qa}\). Coladangelo and Stark (Nat. Commun. 11:3335, 2020) separated \(C_{\rm q}\) from \(C_{\rm qs}\) with 4 × 5 questions and 3 × 3 answers. These are lower levels of the hierarchy.

We know of no earlier game, explicit or not, with three questions per player, commuting value one and finite-dimensional value below one.

### 9.2. Small question and answer sets

* **Two questions.** Gisin, Méthot and Scarani (Int. J. Quantum Inf. 5 (2007), 525–534), Theorem 1: no pseudo-telepathy game has question sets of sizes 2 and \(n\). Their setting is tensor-product strategies and exactly perfect play. Section 5.6 treats commuting value one.
* **Two answers.** A game with two answers for each player and a perfect finite-dimensional strategy has a perfect classical one (Cleve, Høyer, Toner and Watrous). Gao, Yu and Zhi (arXiv:2612.09484) attribute the extension to commuting operators to Yu and Zhi.
* **Three answers.** No priority is claimed here for small answer sets. The first synchronous game with three answers, a perfect commuting strategy and no perfect strategy in \(C_{\rm qa}\) that we are aware of is due to Harris (arXiv:2109.04859, Remark 4.9; Quantum Inf. Comput. 22 (2022)). Harris (arXiv:2305.18116, pp. 20–21) turns it into a graph \(\Gamma\) (called \(H\) there), not explicit, with \(\chi_{\rm qc}(\Gamma)=3<\chi_{\rm qa}(\Gamma)\). These give finite-dimensional value below one without a number. What the game \(C\) adds is an explicit table of moderate size, three answers against two, a quantified gap and a machine-checked proof.
* **Three questions and three answers.** Zambrini Cruzeiro and Cabello (arXiv:2611.36617); see §7.

**Remark (three answers against two; a sketch).** *This remark is a sketch. It is not machine-checked and has not been independently reviewed. It gives finite-dimensional value strictly below one with no quantified gap.* Let \(\Gamma\) be a graph with \(n\) vertices as in the item on three answers above. A perfect commuting strategy for its 3-colouring game may be taken synchronous and tracial (Paulsen, Severini, Stahlke, Todorov and Winter). Alice receives a vertex \(v\) and answers a colour \(a\in\{0,1,2\}\). Bob receives a pair \((w,c)\) of a vertex and a colour and answers yes or no. With probability \(\alpha\) the referee takes \(w=v\) and \(c\) uniform, and the players win when Bob says yes exactly if \(a=c\). With probability \(\beta=1-\alpha\) the referee takes \((v,w)\) a uniformly random ordered edge and \(c\) uniform, and the players lose when \(a=c\) and Bob says yes. The game has \(n\) and \(3n\) questions and 3 and 2 answers.

*Commuting value one.* Take such a strategy for the colouring game, with projections \(P_{v,a}\) in a tracial von Neumann algebra and Bob's projections \(Q_{v,a}\) the corresponding elements of the opposite algebra, so that \(P_{v,a}\psi=Q_{v,a}\psi\). Let Bob say yes on \((w,c)\) with projection \(Q_{w,c}\). The same-vertex test is passed with certainty, and on an edge \(\langle\psi,P_{v,c}Q_{w,c}\psi\rangle=\tau(P_{v,c}P_{w,c})=0\).

*Finite-dimensional value below one.* Suppose a finite-dimensional strategy loses with probability at most \(\varepsilon\). Both players' measurements may be taken projective, by Naimark dilation. Write \(Q_{w,c}\) for Bob's yes operators and \(\delta_{w,c}=\|(P_{w,c}\otimes1-1\otimes Q_{w,c})\psi\|^2\) for the same-vertex loss. Build a three-outcome measurement for Bob at each vertex by asking about the colours in turn: \(R_0=Q_0\), \(R_1=(1-Q_0)Q_1(1-Q_0)\), \(R_2=(1-Q_0)(1-Q_1)(1-Q_0)\). Then \(\|(1\otimes R_b-P_b\otimes1)\psi\|\le3\max_c\delta_{w,c}^{1/2}\), and the colouring game is won by Alice's projections and Bob's \(R\) with probability at least \(1-O((\varepsilon/\alpha)^{1/2}+\varepsilon/\beta)\), with constants depending on the question distribution. So if the new game had finite-dimensional value one, the colouring game would too; since \(C_{\rm qa}\) is closed and the distribution has full support, \(\Gamma\) would have a perfect colouring correlation in \(C_{\rm qa}\), which it does not. Hence the finite-dimensional value is strictly below one. The loss in this argument is of square-root type and no gap is quantified.

### 9.3. Sources used in the construction

The following are the antecedents used in the exposition. The choices of the characteristic, boundary, switches, small tables and placements above describe the present construction. The comparisons below do not assert priority for it.

* **Alekseev, Liu and Thom (ALT)**, arXiv:2609.37761. The relative spectral gap hypothesis and the internality theorem are theirs; they explain the dependence on a normalization result of Thom, which is recorded explicitly in the preliminaries of Gao–Yu–Zhi (arXiv:2610.10248). The proof in §3.4 is a block comparison for the implication we need.
* **Gao, Yu and Zhi**, arXiv:2610.10248. Their compressor construction and central involution are the starting point for the group design. They use characteristic five, a double and a group extension. Their size computation, game definition and incidence law give the first line of the table in §6.3. Part of the Lean development is a port of their formalization.
* **Wang and Zhi**, arXiv:2610.01536. See their polynomial theorem, their pair of groups and their shear certificate. The last uses 3,263 weighted squares for a scaled expression involving \(\Delta^2-\Delta/6\). Equation (8) specifies a different certificate.
* **Gao, Yu and Zhi**, arXiv:2612.09484. Their introduction makes the distinction about perfect games and credits Yu and Zhi for the commuting binary implication. Their separation argument chooses a functional and a positive difference by separation of convex sets. It supplies no numerical value for the gap used here.
* **Mermin and Peres.** The parity obstruction in (10) is the Mermin–Peres square, up to choices of signs and order of the entries. The matrices, parity check and transport used here are given in the text.
* **Slofstra; Slofstra and Vidick.** The embedding method, nonclosure and the approximate representation criterion are due to Slofstra (2019, 2020) and to Slofstra and Vidick (2018). For the solution group correspondence and the history we follow the account in the introduction of Gao–Yu–Zhi (arXiv:2610.10248).
* **Coladangelo and Stark.** The device of a "cartoon proof" preceding the estimates in §1 follows the exposition of their paper.

## Appendix A. Verification status and provenance

This appendix is the one place where the paper says what is machine-checked, what is prose only, and how the paper was produced.

### A.1. Reading the statement from the outside in

The entry point is [DoubleGames.lean](../Connes/DoubleGames.lean#L29). The declaration reads as follows.

```lean
theorem closed : Duo.Result small 61 58 590
```

in namespace `MIPStar.Connes.Double.First`. The sharper bound is [Fjord.lean](../Connes/Phase3Gap/Fjord.lean), in namespace `MIPStar.Connes.Phase3Gap.Fjord`:

```lean
theorem paper : Duo.Result Double.First.small 61 58 302
```

Both are statements about the same term `Double.First.small`. Expand [`Duo.Result`](../Connes/DuoComplete.lean#L34) before following any of the proofs. It quantifies over other games in its final clause. The size assertion concerns actual question and answer sets. The score assertions use the project's game values. The intermediate theorem `at_threshold` has a hypothesis about rectangular matrices. The closed theorem supplies that hypothesis. The theorem `uniform` gives the nine weights directly.

The following index uses the prefix `MIPStar.Connes.` unless a name starts with `MIPStar.`. Links into `Connes/` point at built modules. The files under `unbuilt/` are additional source excerpts for reading only (A.2). The codenames that appear in file and theorem names are explained in the [glossary](../docs/GLOSSARY.md). A module may contain other results beyond the ones listed here. A row can give the formal counterpart of an argument presented differently here. In particular the Lean proof does not need to formalize the cartoon or the limiting argument in order to prove the score bound.

| Statement in the text | Lean declarations and source |
|---|---|
| Explicit boundary, order of the switch and both forms of the sign, §3.2 | [`MIPStar.ConnesCrown.moved`, `rider_cube`, `realization`, `odd`, `odd_pair`, `model`](../Connes/CrownModel.lean) |
| Translation into signed word tests, §§3.2–3.3 | [`Crown.exact_rows`](../Connes/CrownExact.lean), [`Crown.solution`](../Connes/CrownSolution.lean), [`Crown.Witness`](../Connes/CrownWitness.lean) |
| Internality, §3.3 | [`MIPStar.ConnesALT.Internality`](../Connes/AltStatement.lean) and its proof [`MIPStar.ConnesALT.internality`](../unbuilt/AltInternality.lean). See [provenance of the port](../notes/AltPort/README.md) |
| Normalization from the two gaps, §3.4 | [`Thom.internal_of_universal`, `Thom.normalization`, `Thom.marked`](../unbuilt/Thom/Universal.lean), [`Thom.normalization_filter`](../unbuilt/Thom/Filters.lean). [`Thom.rigidity`](../unbuilt/Thom/Main.lean) is an application to the earlier presentation |
| Integer checks in (8) | [`RootSOS.certificate_coeff`, `certificate_cancel`, `certificate_psd`](../unbuilt/RootSOS/Audit.lean) and [`RootSOS.exact_conjugation_gap`](../Connes/RootSOS/Gap.lean) |
| Error versions of the two constituent gaps | [`FiveSharp.weak_core`](../Connes/FiveSharp/Final.lean), [`ShearSharp.shear_weak_gap`](../Connes/ShearSharp/Final.lean). See also the [finite estimates for the six independent inputs](../unbuilt/HeatTight.lean) |
| Perfect frame and old table, §4.1–4.2 | [`Braid.solution`](../Connes/Braid/Assemble.lean), [`Braid.Frame.magic`](../Connes/Braid/FramePoints.lean), [`Braid.Frame.fits`](../Connes/Braid/FramePerfect.lean), [`Weft.Equal.valid` and `perfect`](../Connes/Weft/Equal.lean) |
| Colors, paths, coverage, packing, §4.3–4.4 | [`Double.First.w`, `centers`, `p`, `layout`](../Connes/DoubleFirst.lean), [`Double.unchanged`](../Connes/DoubleTable.lean), [`Double.First.enoughA` and `enoughB`](../Connes/DoubleGames.lean) |
| Perfect nested play, §4.5 | [`Double.full`](../Connes/DoublePerfect.lean), [`Double.co`](../Connes/DoubleComplete.lean), [`Double.First.wins`](../Connes/DoubleGames.lean) |
| Common origin and transport, (12) and (14) | [`Wide.origin`](../Connes/WideOrigin.lean), [`Wide.Moves.route`](../Connes/WideRoute.lean), [`Double.Lift.send`](../Connes/DoubleRoute.lean) |
| Two extractions and repeated copies, §5.3 | [`Double.Raw.middle`](../Connes/DoubleOuter.lean), [`Double.Middle.link` and `along`](../Connes/DoublePaths.lean), [`replace`](../Connes/DoubleCenter.lean), [`inside`](../Connes/DoubleInner.lean), [`Double.Delivered.trial`](../Connes/DoubleRestore.lean) |
| Reading signed words on the state, §5.4 | [`Braid.Frame.walk0` through `walk30`, `canRead`](../Connes/Braid/FrameCycles.lean), [`Braid.return_to_seed`](../Connes/Braid/Vector.lean), [`Arch.read_witness`](../Connes/Arch/Read.lean), [`Weft.forces_of_reading`](../Connes/Weft/Derive.lean), [`Weft.Equal.forces`](../Connes/Weft/Equal.lean) |
| Weighted cut, §5.5 | [`Hinge.extract`](../Connes/HingeExtract.lean) produces [`Weighted.Six.Inputs`](../Connes/Weighted/Interface.lean) |
| Exclusion at the specified tolerances | [`Heat.deny`](../Connes/HeatSign.lean), [`FluxFit.providesSix` and `Six.good` used here](../Connes/HingeFlux.lean#L11), [`Hinge.Flux.denial` and `Hinge.Flux.no`](../Connes/HingeFlux.lean) |
| Conversion to a score | [`Double.extract` and `Double.sound`](../Connes/DoubleSound.lean), [`Double.finite` and `Double.result`](../Connes/DoubleComplete.lean), [`Double.First.at_threshold` and `closed`](../Connes/DoubleGames.lean) |
| Minimal question counts and the binary restriction, §5.6 and §6.3 | [`Binary.questions_left`, `questions_right`, `binary` and `necessary`](../Connes/Binary/Main.lean) |
| Alternative ternary game, §6.3 | [`Clip57.sizes` and `separation`](../Connes/Clip57.lean), [`Clip57.exact_count`](../unbuilt/Clip57Counts.lean) |
| Lower bounds, §7 | [`MIPStar.LowerBd.three_needs_four`, `binary_needs_six`, `small_answers_questions`, `three_two_six`, `total_size`, `total_bits`, `fixed_bits`](../Connes/LowerBd/Bits.lean); [`MIPStar.LowerBd.support_size`, `support_bits`](../Connes/LowerBd/Support.lean) |
| Constant gap, §8 | [`MIPStar.GapFormal.questions31`](../Connes/GapFormal/Questions.lean), [`questions31_answers`, `questions31Game`](../Connes/GapFormal/NamedQuestions.lean), [`MIPStar.GapFormal.HalfGap.half_gap_bytes`](../Connes/HalfGap/Main.lean), [`scalePriceGame`](../Connes/GapFormal/NamedScalePrice.lean), [`MIPStar.GapFormal.scale_price` and `scale_price_bytes`](../Connes/GapFormal/ScalePrice.lean), [`MIPStar.GapFormal.correlated_power`](../Connes/GapFormal/Correlated.lean) |

### A.2. What has been checked

| Level | What it means | Which statements |
|---|---|---|
| **Machine-checked** | The statement is a Lean theorem in the accompanying repository, built from source by its default build, and the repository's check files print the statement and its axioms, which are `propext`, `Classical.choice` and `Quot.sound` only. No person has reviewed that the formal statements express the intended mathematics. | The theorem of §2 at exponent 590 (`Double.First.closed`, `Double.First.uniform`) and at exponent 302 (`Phase3Gap.Fjord.paper`); the minimality of three questions (`Binary.necessary`); the companion theorem (`Clip57.separation`, `Clip57.sizes`); the seven games of Appendix B; the lower bounds of §7; the theorems of §8; attainment of commuting value one (`Attain.perfect_realization`). |
| **Machine-checked, and examined by a second AI system** | In addition, an AI system other than the one that wrote the proof rebuilt the whole import closure from source in a clean directory, read the statement and the definitions it uses, and printed its axioms. | `Clip57.separation` only. Afterwards the part of the proof that is ported from Gao–Yu–Zhi's formalization was reduced and partly replaced by a support library; the statement, the game and the definitions it uses were not touched. ([build log](../logs/fresh-clone-build.log), [statement and axiom check](../logs/fresh-clone-check.log) of a later, reduced build.) |
| **Historical checks only** | The original working development contains additional proofs. Some source excerpts are reproduced in `unbuilt/` for reading. | Internality, normalization, auxiliary certificates and the separate tuple count `Clip57.exact_count`. These excerpts are unnecessary for the game theorems. |
| **Prose only** | An argument in this paper with no formal counterpart. | The cartoon of §1, the limiting proof of the key lemma in §3.3–3.4, the remark in §4.5 on what the players share, the single-cut argument of §5.4, the sketch in §9.2, and all discovery narrative. |
| **Not in this paper** | Claims made in notes or in a separate development and not proved in the accompanying repository. | Sharper exponents, further games, stronger lower bounds and smaller communication bounds; they are listed, marked as unverified, in the repository's [docs/UNPORTED.md](../docs/UNPORTED.md). |

Some points need care when reading the formal statements.

* **Two exponents.** The prose of §§3–5 explains the bound \(2^{-590}\). The bound \(2^{-302}\) is proved in Lean only. In both cases the kernel checked a formal proof, which is organized differently from the prose; the prose is an explanation and has not been compared with the formal proof line by line.
* **Explicit games and existence statements.** \(D\), \(C\) and the games of Appendix B are named computable terms. The games of §8 are noncomputable, with components selected by classical choice; two are named definitions, and `half_gap_bytes` states existence only.
* **Value one.** The formal statements say that the commuting value, a supremum, equals one. A separate theorem, `Attain.perfect_realization`, says that every finite game of commuting value one has a commuting-operator strategy that wins with probability exactly one. Its proof is by compactness. For \(D\) and \(C\) the formal proofs also construct such a strategy, as §4.5 does in prose.
* **Executable checks.** Comparisons of the evaluated games with printed tables, and counts such as 424 pairs and 1,546 winning tuples for \(C\), are outputs of running the definitions. They are not theorems.

The repository's [trust guide](../docs/TRUST.md) lists the roughly 400 lines of definitions and statements that a reader needs to examine, and further caveats. Its [build notes](../docs/BUILD.md) give the commands, costs and logs.

The records below concern the main game and distinguish the original working development from the later rebuilds.

* **Game theorem.** The [batch log](../logs/c38.txt) records the successful checks of the twenty Double modules. The [axiom report](../logs/DoubleGames.log) for `closed` lists only `propext`, `Classical.choice` and `Quot.sound`.
* **Second rebuild of the game theorem.** On 18 December 2026 a second AI system (the one that examined the companion theorem) copied the modules that contain something either theorem depends on, removed the declarations that neither theorem uses, and rebuilt the result from source in a clean directory. [Its check](../logs/double-rebuild-check.log) prints the statement of `Double.First.closed`, the definition of `Duo.Result`, the sizes (3, 3, 61, 58), nine weights of one, 6,735 winning tuples, and the axioms `propext`, `Classical.choice`, `Quot.sound` for `Double.First.closed`, `Hinge.Flux.no` and `Binary.necessary`. This is evidence that the proof does not depend on a stale object file or on the original build setup. This was a rebuild from source; unlike for the companion theorem, it did not include a separate reading of the statement and its definitions. It used an earlier, larger version of the Gao–Yu–Zhi port.
* **Kernel replay.** The [root list](../logs/kernel20261217T183145955798/request.json) includes `Double.First.closed` and `Hinge.Flux.no`. The [log](../logs/kernel20261217T183145955798/replay.log) records a fresh kernel importing Mathlib, reading 2,018 project object files as data and rechecking 29,482 constants including 24,884 theorems. All 60 selected roots were reached with unchanged type and body. A replay guards against a stale or corrupted object file. It is not a review of what the statement says.
* **Table.** In [double_table.txt](../data/double_table.txt), `W x y 1` gives the nine equal weights and `V x y a b` lists the winning tuples. All indices begin at zero. The [separate reconstruction](../data/double_check.py) was compared with the [Lean export](../logs/DoubleExport.log) on all 31,842 entries, of which 6,735 win. The theorem refers directly to the Lean game. The printed table and the programs that found the placement are convenient ways to inspect it.
* **Structural route.** The [internality proof](../logs/AltInternality.log) was checked in the original working development, as was the normalization work, whose log is not reproduced. The internality proof uses a compatibility port of Gao–Yu–Zhi's formalization, with their authorship and revision recorded [here](../notes/AltPort/README.md#L3). Proving the implications used here does not amount to verifying every result of ALT or Thom.
* **Exposition.** The discovery narrative, the cartoon, the choice of pictures and the short limiting proofs are paper explanations. In particular (4) and the single-cut argument explain *why* there should be a gap. The numerical implication used by `closed` is (5) at the stated tolerance, and the two quantitative lemmas of §5.5 are described here but proved only in Lean. No claim of best gap, or of fewest answers for a three-question game, is intended.

The Gao–Yu–Zhi port is reached through one interface. Its upstream revision, attribution and licence (MIT) are recorded in [the third-party notes](../third_party/gao-yu-zhi/README.md).

### A.3. Provenance

The Lean proofs and most of the prose of this paper were produced by AI systems under the author's direction; this includes the construction, the searches that produced the tables, and the first draft of the text with its discovery narrative. The "we" of the exposition is an expository convention. All theorems listed as machine-checked in A.2 are checked by the Lean kernel. The prose has not been peer reviewed, and the checks described in A.2 beyond the kernel's were carried out by AI systems. Where a Lean proof exists, a claim rests on the kernel and on the match between the formal statement and the prose, not on the prose argument.

## Appendix B. Other points on the trade-off between questions, answers and gap

The accompanying development contains the following related explicit games. Six use a single Mermin–Peres square ahead of the table of tests. The first row uses two nested squares. Each row gives a Lean theorem asserting the indicated sizes, commuting value 1 and finite-dimensional value at most \(1-2^{-b}\). In each game every question pair has weight one; this is not part of the theorems in the table but follows from general lemmas of the development and is confirmed by evaluating the tables. No prose proofs are given here. The proofs named in the first column use a finite obstruction [`Skew.no`](../Connes/SkewSwing.lean) with tolerance \(2^{-196}\), a variant of (5). For each table a sharper exponent is proved in [Fjord.lean](../Connes/Phase3Gap/Fjord.lean), in namespace `MIPStar.Connes.Phase3Gap.Fjord`, under the theorem name given in the last column.

| Lean theorem | Questions | Answers | Gap | Remark |
|---|---|---|---|---|
| [`Tradeoff.Shard55.closed`](../Connes/Tradeoff/Shard55.lean) | 3 × 3 | 58 × 55 | \(2^{-620}\) | two nested squares, as in the main game \(D\); \(2^{-346}\) by `trade` |
| [`Tradeoff.Single10.closed`](../Connes/Tradeoff/Single10.lean) | 10 × 10 | 16 × 16 | \(2^{-591}\) | \(2^{-317}\) by `ten` |
| [`Tradeoff.Single11.closed`](../Connes/Tradeoff/Single11.lean) | 11 × 11 | 16 × 16 | \(2^{-541}\) | \(2^{-294}\) by `eleven` |
| [`Tradeoff.Single13x8.closed`](../Connes/Tradeoff/Single13x8.lean) | 13 × 8 | 16 × 16 | \(2^{-579}\) | \(2^{-317}\) by `thirteen` |
| [`Tradeoff.Single14x8.closed`](../Connes/Tradeoff/Single14x8.lean) | 14 × 8 | 16 × 16 | \(2^{-529}\) | \(2^{-294}\) by `fourteen` |
| [`Tradeoff.Single17x12.closed`](../Connes/Tradeoff/Single17x12.lean) | 17 × 12 | 16 × 16 | \(2^{-492}\) | \(2^{-290}\) by `seventeen` |
| [`Tradeoff.SingleWing.closed`](../Connes/Tradeoff/SingleWing.lean) | 13 × 16 | 16 × 8 | \(2^{-796}\) | eight answers for Bob; \(2^{-355}\) by `wing` |

For orientation, the two games of §2 are 3 × 3 questions with 61 × 58 answers and 150 × 86 questions with 3 × 2 answers. The table shows that between those extremes a few more questions buy much smaller answer sets at a similar gap.

## References

* V. Alekseev, J. Liu and A. Thom, *Spectral gap, internality of relative commutants, and non-hyperlinear groups*, arXiv:2609.37761 (2026).
* R. Cleve, P. Høyer, B. Toner and J. Watrous, *Consequences and limits of nonlocal strategies*, Proc. 19th IEEE Conference on Computational Complexity (2004), 236–249.
* A. Coladangelo and J. Stark, *An inherently infinite-dimensional quantum correlation*, Nat. Commun. **11** (2020), 3335; arXiv:1804.05116.
* T. Fritz, *Tsirelson's problem and Kirchberg's conjecture*, Rev. Math. Phys. **24** (2012), 1250012.
* M. Gao, T. Yu and L. Zhi, *An explicit counterexample to Tsirelson's problem via a linear system game*, arXiv:2610.10248 (2026).
* M. Gao, T. Yu and L. Zhi, *Separating quantum models in the synchronous Tsirelson problem*, arXiv:2612.09484 (2026).
* N. Gisin, A. A. Méthot and V. Scarani, *Pseudo-telepathy: input cardinality and Bell-type inequalities*, Int. J. Quantum Inf. **5** (2007), 525–534; arXiv:quant-ph/0610175.
* S. J. Harris, *Synchronous games with \*-isomorphic game algebras*, Quantum Inf. Comput. **22** (2022), 924–946; arXiv:2109.04859.
* S. J. Harris, *Universality of graph homomorphism games and the quantum coloring problem*, arXiv:2305.18116 (2023).
* Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP\* = RE*, arXiv:2001.04383 (2020).
* M. Junge, M. Navascués, C. Palazuelos, D. Pérez-García, V. B. Scholz and R. F. Werner, *Connes' embedding problem and Tsirelson's problem*, J. Math. Phys. **52** (2011), 012102.
* N. D. Mermin, *Simple unified form for the major no-hidden-variables theorems*, Phys. Rev. Lett. **65** (1990), 3373–3376.
* A. Natarajan and T. Zhang, *Quantum free games*, arXiv:2302.04322 (2023).
* N. Ozawa, *About the Connes embedding conjecture: algebraic approaches*, Jpn. J. Math. **8** (2013), 147–183.
* V. I. Paulsen, S. Severini, D. Stahlke, I. G. Todorov and A. Winter, *Estimating quantum chromatic numbers*, J. Funct. Anal. **270** (2016), 2188–2222.
* A. Peres, *Incompatible results of quantum measurements*, Phys. Lett. A **151** (1990), 107–108.
* W. Slofstra, *The set of quantum correlations is not closed*, Forum Math. Pi **7** (2019), e1.
* W. Slofstra, *Tsirelson's problem and an embedding theorem for groups arising from non-local games*, J. Amer. Math. Soc. **33** (2020), 1–56.
* W. Slofstra and T. Vidick, *Entanglement in non-local games and the hyperlinear profile of groups*, Ann. Henri Poincaré **19** (2018), 2979–3005.
* J. Wang and L. Zhi, *Explicit polynomial counterexamples to Connes' embedding conjecture*, arXiv:2610.01536 (2026).
* E. Zambrini Cruzeiro and A. Cabello, *Nature's simplest perfect strategy*, arXiv:2611.36617 (2026).

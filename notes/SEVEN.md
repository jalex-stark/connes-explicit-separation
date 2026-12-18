# Thirty signed relations suffice

This is my shortest route here from a structural theorem to a concrete obstruction. It is a modification of the group construction of Gao–Yu–Zhi (GYZ), arXiv:2610.10248v2, [§3, lines 65–246](arxiv/2610.10248/03-kazhdan-compressor-pair-rezhi.tex), [§4, lines 1–101](arxiv/2610.10248/04-central-involution-rezhi.tex). The proof uses the **internality theorem** of Alekseev–Liu–Thom (ALT), arXiv:2609.37761v2, [lines 150–188](arxiv/2609.37761/final-arxiv2.tex). I have not independently verified that whole preprint. The reductions below, the smaller numbers and the data files are results of this investigation. I make no claim of priority. The Lean proofs stop at an explicitly stated group hypothesis. No game search, undecidability argument, or citation to the GYZ game gap is needed.

**Shortest object to inspect.** [quartic32.tsv](quartic32.tsv) defines an integer noncommutative polynomial in 32 variables. It is zero in a specified separable \(\mathrm{II}_1\) factor. Assuming the group implication proved on paper in §1, its normalized trace has a **strictly positive infimum on all square complex matrices**, in arbitrary dimension, with no norm constraint. See §4 for the formula and checked implications.

**Smallest answer alphabets.** [seven_trit_bit_tests.tsv](seven_trit_bit_tests.tsv) gives a Boolean game with a perfect commuting strategy and \(\omega_q<1\) under that same input. Read one uniformly sampled row, send the two one-based questions and check bit \(2a+b\) of the hexadecimal mask, starting at bit 0. No oracle or choices are involved in specifying it. A full rational winning correlation is included. See §5 for all variants.

## 1. The compressed group argument

Use \({}^g x=gxg^{-1}\), \([x,y]=xyx^{-1}y^{-1}\). In [seven.tsv](seven.tsv) lower case denotes a generator, upper case its inverse. For unitary variables \(a,b,c,r,t,y,z\), evaluate the word column as \((-1)^{\rm rhs}I\). Free and cyclic reductions give equivalent tests because the right side is central. The total lengths before and after reduction are 324 and 292, maxima 43 and 31. Abbreviate
\[
 d={}^r c,\quad e={}^{r^{-1}} c,\quad
 u={}^r t,\quad v={}^{r^{-1}}t,\quad
 p=[t,u],\quad q=[u,v],\quad w=[d,{}^t y].
\]

| Rows | Requirements |
|---|---|
| 1–4 | \(a^5=b^5=c^5=1,\ [c,d]=1\) |
| 5–14 | \([a,b]\) commutes with \(a,b\). \([c,a]\) commutes with \(a,c,d,e\). \([b,c]\) commutes with \(b,c,d,e\). |
| 15–18 | \(r^3=1,\ [t,p]=[u,p]=1,\ [q,p]=u\) |
| 19–25 | \(r\) commutes with \(a,b\). \(t\) commutes with \(a,b,c,e\). \({}^t d=[[c,a],[b,d]]\). |
| 26–29 | \(y\) commutes with \(a,b,c,r\). |
| 30 | \([z,w]=-I\), equivalently \(wz=-zw\). |

**The group input.** In the unitary group of every tracial matrix ultraproduct, rows 1–29 imply \(w=1\). This immediately precludes row 30. No involution or finite order is required of \(t,y,z\).

Here is the deduction. Put \(H=\langle a,b,c,d,e\rangle\). The subgroups generated respectively by \(a\), \(b\), and \(c,d,e\) are abelian of exponent dividing five. Conjugation by \(r\) fixes the first two generators and cycles \(c,d,e\), so \([c,d]=1\) gives the other commutations. Likewise the ten centrality tests give central commutators within each pair of subgroups. The elementary angle argument of [KAZHDAN.md §1](KAZHDAN.md) gives a displacement gap at least \(1/10\) for these five generators in every unitary representation.

Set \(s_{12}=t,s_{23}=u,s_{31}=v,s_{13}=p,s_{21}=q,s_{32}=[v,t]\). Conjugation by \(r\) cycles the subscripts. The three cyclic defining commutators give the three forward shear laws, and \([q,p]=u\) and its rotates give the other three. The commutations with \(p\) and their rotates assert that each pair in the same row or column commutes. Thus these are exactly the hypotheses of [KAZHDAN.md §2](KAZHDAN.md). That proof uses an [integer certificate](shear_gap.tsv) and the elementary relations alone. In particular no presentation of \(\mathrm{SL}_3(\mathbb Z)\) is assumed.

The rotation normalizes \(H\), and \(tHt^{-1}\le H\) by rows 21–25, hence also for \(u,v\). The nearest-point argument of [KAZHDAN.md §3](KAZHDAN.md) combines the gaps. The nine generators \(a,b,c,d,e,r,t,u,v\) have displacement gap at least \(19/1700\) in every unitary representation. Apply both estimates to conjugation on \(L^2(M)\), with \(M\) the tracial matrix ultraproduct. In ALT's normalization both gaps are at least \(1/3600\). Its theorem now makes both
\[
      A=H'\cap M,\qquad B=\langle H,r,t\rangle'\cap M
\]
internal. Use [NORMALIZATION.md §§1–3](NORMALIZATION.md) with \(S\) the adjoints of the nine generators. Indeed \(S'\cap M=B\subseteq A\), and \(U A U^*\subseteq A\) for \(U\in S\) by the stated compressions. The two-algebra estimate there proves equality. Consequently \({}^t y\in A\), since \(y\in A\) by rows 26–29. This proves \(w=1\).

This proof uses **two** internal algebras. A counterexample in [NORMALIZATION.md §5](NORMALIZATION.md) shows the problem with dropping the second. Small errors in the original relators do not directly give the above spectral gaps for the finite matrices. The estimates for **exact** representations do not by themselves produce a numerical game gap.

## 2. Two realizations outside the matrix ultraproducts

**A model with computable moments.** Use the minus summand of the discrete group factor construction in [MOMENTS.md §§1–3](MOMENTS.md). In its notation choose the elementary matrices
\[
 a=e_{23}(1),\quad b=e_{31}(1),\quad c=e_{12}(x_1),
\]
the exponent rotation \(r=(123)\), shear \(t=s_{12}\), and the old \(b,z\) as the new \(y,z\). Thus \(d=e_{12}(x_2)=h,\ e=e_{12}(x_3)\). In row 25 the inner commutators are \(e_{13}(x_1)\) and \(e_{32}(x_2)\). Their commutator is \(e_{12}(x_1 x_2)={}^t d\). The old \(b\) commutes with \(a,b,c,r\) since these belong to the amalgamating positive subgroup. The word \(w\) is precisely the old marked word, so \(z\) anticommutes with it. In this model \(w\) has infinite order.

[seven.py](seven.py) gives the exact spelling in the older twelve involutions, checks the elementary matrices and all 30 signed traces including both versions of the words. See [seven.log](seven.log). Every word trace is \(0,1\) or \(-1\), computed by [moment.py](moment.py). For a unitary \(U\), trace \(\pm1\) implies \(U=\pm I\) here by faithfulness and expansion of \(\|U\mp I\|_2^2\).

**A separate model checked in Lean.** Work on three component functions on \(\mathbb Z^3\) with values in \(\mathbb F_5\), with one extra bit. Use the same elementary matrices, exponent rotation and shear acting on coefficients as permutations, leaving the bit unchanged. Now \(y\) flips the bit exactly if all three components are supported in the nonnegative orthant. The first three elementary actions and rotation preserve this test in both directions. On \((0,\delta_0,0)\) the conjugate \(t^{-1}dt\) adds a coefficient at \((-1,1,0)\) in component 1 and changes the test. Thus the two bit-flip tests in \(w\) differ somewhere, so \(w\ne1\) and \(w^2=1\).

See [Spin.lean](Spin.lean), [Guard.lean](Guard.lean) and [Six.lean](Six.lean). Take the countable group generated by these **six** permutations, enlarge its left action by the finitary permutations as in [ROUTE.md §§3,6](ROUTE.md), and use the group von Neumann algebra of this countable ICC group. [Swaps.lean](Swaps.lean) supplies a unitary \(z\) anticommuting with the image of the marked involution inside the enlargement. Thus [Six.lean](Six.lean) proves `tuple` unconditionally. The enlargement matters. I am not calling the original six-generator group ICC, or identifying this model with the computable-trace model.

In particular the six-generator group, presented here by its action, cannot inject into such a unitary ultraproduct given §1. The finitely presented group on six letters with just rows 1–29 has the same obstruction, since the action certifies that \(w\) is nontrivial there. No algorithm for the word problem of the latter group is presumed.

## 3. From words to multiplication tests

[seven_products.tsv](seven_products.tsv) and the `words` and `products` lists of [seven.json](seven.json) have 76 names \(X_0,\ldots,X_{75}\), where \(X_0=1\) and the next seven are \(a,b,c,r,t,y,z\). Each of 98 rows reads
\[
                 X_i X_j = (-1)^f X_k.
\]
Only the last is negative. Powers use repeated squaring, \(D={}^r c\) uses \(rc=Dr\), and \(P=[t,u]\) uses \(P(ut)=tu\). Use a fresh name for each intermediate product and reuse the shared subexpressions. [seven_table.py](seven_table.py) implements this rule. A solution of §1 extends by evaluating its words. Conversely [SevenTable.lean](SevenTable.lean) checks recovery of all 29 hypotheses and the last signed relation. Its sign is written \(j\) acting on the left.

In the games these products have to run on the three ordered pairs \(12,23,13\), one per factor slot. Encode an occurrence of a name on a directed pair \(i\to j\) by the forward letter when \(i<j\), its inverse otherwise. Each product chooses a permutation \(i,j,k\) and uses \(i\to j,j\to k,i\to k\). When reoriented this is still a triangular product, for the scalar sign \(\pm1\). To force consistency for a name use a contiguous arc of
\[
                   12,\ 13,\ 23,\ 21,\ 31,\ 32
\]
cyclically. Consecutive copies share a start or an end, so adding the identity on the third pair makes them equal as directed labels. Some copies have been identified when their relative word in the concrete model is the identity. This can only strengthen the tests for soundness. [packing.txt](packing.txt) records the arcs as bit strings, then one permutation index per row. The short finite search [improve_seven.py](improve_seven.py) is optional.

The resulting `bridges` and `gates` of [seven.json](seven.json) specify **126 edges** and **146 products**. Edge IDs and types start at 0. Types 0, 1 and 2 mean \(12,23,13\). IDs 0, 1, 2 are the three identity edges. A row \((i,j,k,f)\) uses these three types in order, with the same meaning as before. [pack_check.py](pack_check.py) checks the arcs, all signed products, trace orthogonality within each edge type, incidence, connectivity, and positive occurrences of all three final edges. [SevenCircuit.lean](SevenCircuit.lean) proves that the actual 146 equations plus the identity slots imply the 98 raw tests, even with the stated sign assumption \(j^2=1\). Thus the conclusion \(j=1\) follows from §1. There is no reliance on optimality of the packing.

## 4. A quartic test and a direct factor proof

Read each row \((f,i,j,k,l)\) of [quartic32.tsv](quartic32.tsv) with \(X_0=I,\ X_{-h}=X_h^*\). Add the term
\[
        |X_i X_j-(-1)^f X_k X_l|^2,\qquad |D|^2=D^*D .
\]
Call the sum \(P(X)\). Rows 1–32 test \(X_h^*X_h=I\), the next 54 compare two monomials, and the last tests the anticommutator of \(X_{32},X_7\). The independent variables use labels **1 through 32**. In Lean they are `Fin 32`, starting at 0.

[quartic32.py](quartic32.py) eliminates 43 of the 75 nonidentity names in §3. No product row has two eliminated occurrences. On unitaries, solve the row for its eliminated letter using an adjoint if necessary. Equate the resulting signed two-letter expressions for each such letter. This removes 43 comparisons. The new variables 1–7 are the original seven letters and 32 is the old number 74, namely \(w\). [Slots.lean](Slots.lean) and [SlotLogic.lean](SlotLogic.lean) verify both directions for the positive comparisons. [Poly32.lean](Poly32.lean) proves \(P=0\) in the concrete factor. No external hypothesis occurs in that theorem.

Use \(q(D)=\mathrm{Tr}(D^*D)/n\) on \(n\times n\) matrices. Under §1 there is an \(\varepsilon>0\), independent of \(n\), such that if unitaries satisfy the 54 comparisons with each squared error \(<\varepsilon\), then \(q(U_{32}-I)\le1/2\). Otherwise choose counterexamples with tolerance \(1/(k+1)\). They give exact comparisons and \(U_{32}\ne I\) in the metric quotient along any free ultrafilter. This contradicts §1 by recovery. [SlotMetric.lean](SlotMetric.lean) checks this with one such filter satisfying the predicate `Rigidity`.

For arbitrary square matrices let \(L\) be the normalized trace of the first 86 terms. Extend the polar part of each matrix \(X\) to a unitary \(U\). As in [ROUTE.md §4](ROUTE.md), both \(q(X-U)\) and \(q((X-U)^*(X-U))\) are at most \(q(X^*X-I)\). This holds for adjoints too. Thus for a two-letter product the squared rounding error is at most 3 times the sum of the corresponding two defects, at most \(6L\), even for repeated letters. For each comparison after rounding, the squared error is at most \(3(6L+L+6L)=39L\).

If \(39L<\varepsilon\), then \(q(U_{32}-I)\le1/2\). The squared commutator with \(U_7\) is at most 2, hence the squared anticommutator is at least 2 by the parallelogram identity. Its upper bound by [SumSquares.lean](SumSquares.lean) is 18 times the sum of the two unitarity defects plus 4 times the unrounded squared anticommutator, at most \(18\,\mathrm{tr}_n P\). If \(39L\ge\varepsilon\), use positivity. This proves
\[
                \mathrm{tr}_n P\ge\min(\varepsilon/39,1/9).
\]
[Bound32.lean](Bound32.lean) checks this including the unrestricted domain, and [quartic32.log](quartic32.log) records numerical controls. It is a fixed polynomial with different trace infima. The proof here gives no numerical shift for a polynomial of opposite signs.

**A direct route to the repository statement.** A unital complex star homomorphism into \(R^\omega\) would transfer the 54 comparisons and give trace zero for the last slot by anticommutation, even without an assumed trace identity. Take the 65 letters \(1,X_i,X_i^*\) and their \(65^2\) ordered two-letter products in the target. [Partial.lean](Partial.lean) gives finite unitaries preserving every true product to any accuracy while keeping every trace-zero entry separated from the identity. Take a metric quotient along a free filter with §1. The multiplication on these product names identifies the unit by idempotence, the inverse by cancellation, and all equal names by multiplication with the unit. It transfers all 54 comparisons and keeps \(w\ne1\). Contradiction.

[SlotMap.lean](SlotMap.lean) formalizes this for a single filter finer than `atTop` with the stated hypothesis and **every** target ultrafilter \(\omega\). The source is the second factor in §2. Theorems `MIPStar.ConnesThirty.no_map` and `from_small` start from `Rigidity` and the filter conditions. The latter concludes `¬ Hyperfinite.ConnesEmbedding ω` in the project definition. Theorem `quartic` uses the same input for a free ultrafilter. The exact argument deriving the input in §1, including the application of ALT, is on paper. The [reference traces](route.log) also check that no earlier Connes conclusion or halting reduction is a dependency.

## 5. Printed games and correlations

All the following conclusions use §1 for soundness. Completeness uses §2's computable model and is independent of ALT. For a Boolean verifier use a uniform random row of the indicated file after the header. Send \(x,y\) as printed. With \(k\) Bob answers, accept iff the hexadecimal mask has bit \(ka+b\) set. Answers and bit positions start at 0. Omitted question pairs receive weight zero.

| Verifier | Questions | Answers | Tests | Achievable finite loss |
|---|---:|---:|---:|---:|
| [seven_trit_bit_tests.tsv](seven_trit_bit_tests.tsv) | \(967\times759\) | \(3\times2\) | 6,429 | \(8/19287\) |
| [seven_trit_tests.tsv](seven_trit_tests.tsv) | \(967\times967\) | \(3\times3\) | 12,307 | \(16/36921\) |
| [seven_triangle_tests.tsv](seven_triangle_tests.tsv) | \(278\times278\) | \(4\times4\) | 1,430 | \(1/1430\) |

All three have \(\omega_{qc}=1>\omega_q\). The last column gives **upper bounds** on the gaps. These use identity substitutions, keeping the actual tests. See the controls in [TRIANGLES.md §3](TRIANGLES.md) and [TRITS.md §3](TRITS.md). There is no minimality claim for the question counts. Up to exchanging parties, \(3\times2\) is minimal for the answer counts in this perfect-score problem. With binary answers on both sides the implication graph of the forbidden pairs gives a deterministic perfect response whenever there is a perfect commuting response, by [TRITS.md §6](TRITS.md).

### How to check the substitution in the game proofs

Use the 126 edges and 146 signed gates of §3 everywhere in place of the larger list. Identity edges are 0, 1, 2. The only negative gate is the last, with edges \(124,122,31\). They all occur in positive gates. Starting with those three edges, adding the incident triangles including the identity triangle reaches every edge. Words on distinct edges of the same type have trace-zero relative product. These are the data-dependent facts used in the cited proofs. The [packing check](pack_check.log) and [second reconstruction](seven_validate.log) verify them and the tests. Use [SevenCircuit.lean](SevenCircuit.lean) in place of the older circuit whenever unitary multiplication has been obtained in the common corner.

* **Four answers.** [TRIANGLES.md §§3–5](TRIANGLES.md) uses a magic square to fix a frame, 126 edge measurements and 146 gate measurements, giving \(6+126+146\) questions and \(278+2(9+126+3+3\cdot146)\) tests. The perfect model acts by left and right multiplication in the tracial Hilbert space of a fourfold matrix amplification. For soundness, the spectral-cut argument there turns a sequence of arbitrary finite strategies into an exact synchronous table of projections in a tracial matrix ultraproduct. The frame and propagation turn the projections into corner unitaries. The three identity edges fix the coordinates. The 146 products would then hold with sign minus the corner unit, contradicting §3.
* **Three answers.** [TRITS.md §§2–4](TRITS.md) adds the identity triangle, giving 147. Use one coordinate question, \(3\cdot126=378\) edge phase questions, and \(4\cdot147=588\) gate questions. In the commuting model the three phases are cube roots of unity. In a putative perfect matrix limit no phase relation needs to be assumed. Summing the twelve squares per gate forces the matrix identities, the sign coefficients force zero diagonal blocks, and the \(13\) block gives multiplication. This time the common corner has trace \(1/3\).
* **One side binary.** Use three coordinate bits and two bits per edge phase. There are \(3+3\cdot378+9\cdot588=6429\) tests. The mirroring, support correction and gate diagonal estimates in [TRITS.md §5](TRITS.md) give a finite strategy conversion with
  \[
     12307\,\ell_{33}\le298117\cdot6429\,\ell_{32},
     \qquad 298117=1+14(378+5292)+(124/3)5292 .
  \]
  Here \(\ell\) is average loss and \(5292=9\cdot588\). This proves a strict gap by transfer without a synchrony assumption on a bit-answer competitor.

### Raw arrays and a binary payoff

All arrays are gzip-compressed row-major unsigned bytes. Use the stated divisors, including when every numerator is even. In a full array with \(k\) answers, index row \(k(x-1)+a\) and column \(k(y-1)+b\) starting at 0. Each entry is the joint conditional probability. Untested pairs are included.

| File | Raw shape | Divisor | Gram rank |
|---|---:|---:|---:|
| [seven_triangles.u8.gz](seven_triangles.u8.gz) | \(1112^2\) | 64 | 218 |
| [seven_trits.u8.gz](seven_trits.u8.gz) | \(2901^2\) | 108 | 255 |
| [seven_binary.u8.gz](seven_binary.u8.gz) | \(276^2\) | 108 | 129 |

The ranks follow from the spanning arguments in [TRIANGLES.md §6](TRIANGLES.md), [TRITS.md §3](TRITS.md) and [BINARY.md §1](BINARY.md). For the first count \(4+126+36+1+51=218\), using the numbers of type-12 and type-23 edges. For the other two count \(3+2\cdot126\) and \(3+126\), respectively. To get the trit-bit table, take the trit columns \(0,1,2\), followed by \(3j,3j+1\) for \(1\le j\le378\). The \(y\)-th such column gives answer 1. Subtract from \(1/3\) for answer 0. The binary file is just \(B_{xy}=p(1,1\mid x,y)\). Complete it as \((1/3+B_{xy},1/3-B_{xy},1/3-B_{xy},B_{xy})\) in order \(00,01,10,11\).

[seven_binary_bell.tsv](seven_binary_bell.tsv) gives integer coefficients of a cost \(L=\sum C_{xyab}p(a,b\mid x,y)\), absent rows zero. By [BINARY.md §§1–3](BINARY.md), \(L\ge0\) on the commuting set, with equality on the given array, whereas \(\min_{C_{qa}}L>0\). Here it is essential that all three edges of the negative triangle also appear positively, and that propagation reaches all edges. The resulting payoff with question weights equal to each row's coefficient range and conditional reward equal to the row maximum minus the coefficient, divided by that range, has score
\[
              (57476-L)/88806 .
\]
Ignore zero-weight pairs. The commuting optimum is \(28738/44403\), strictly above the finite supremum. This is a **nonperfect** binary payoff.

Two corollaries use [BINARY.md §§4–5](BINARY.md). For any common yes probability in \((0,1)\setminus\{1/2\}\) there is a synchronous binary table in \(C_{qc}\setminus C_{qa}\) with at most 279 questions. Also retaining both signs per edge gives a rational \(402\times402\) tracial Gram matrix of projections of rank 129 outside the closure of the finite positive semidefinite matrix Grams, since \(3+2\cdot126+147=402\).

### What was actually checked

[seven_data.py](seven_data.py) generated the arrays and masks. [validate_tables.py](validate_tables.py) with `--seven` independently reconstructs the four-answer and binary arrays from integer vectors and checks the mask and payoff calculations. [check_trits.py](check_trits.py) with `--seven` independently evaluates the group and phase products, including all 8,415,801 trit entries and all 733,953 trit-bit laws. See [seven_data.log](seven_data.log), [seven_validate.log](seven_validate.log), [seven_phases.log](seven_phases.log). [query.py](query.py) reads the files with standard Python.

The TSV parsers, probability calculations, links from game limits to projections, and group representation estimates are **not** an end-to-end Lean verification. The [verification register](VERIFICATION.md) gives exact theorem statements and axiom checks, including the purely algebraic circuit implication, the concrete source, and the conditional negative answer. The gap proofs are structural and use limits. None uses the fact that the repository already proves the negative answer by a different method.

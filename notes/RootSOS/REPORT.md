# Six shear generators and the finite heat estimates

The namespace is `MIPStar.Connes.RootSOS`. The main imports are
`scratch.connes.RootSOS.Gap` for the conjugation inequality and
`scratch.connes.RootSOS.Heat` for the finite ALT interface. The separate
`Audit` module states the coefficient and positivity checks on the actual data.

## What the kernel checks

The six names correspond to root positions 12, 13, 21, 23, 31, 32. For each ordered triple of
distinct indices, write x = sᵢⱼ, y = sⱼₖ and z = sᵢₖ. The three unsigned laws
are [x,z] = 1, [y,z] = 1 and [x,y] = z with [x,y] = xyx⁻¹y⁻¹. `Spec.lean`
pins down their order and meaning, and `Interface.lean` uses squared normalized
Hilbert–Schmidt distance ≤ ε². In any bi-invariant pseudometric, `Costs.lean`
derives the three remaining mixed and negative sign choices at cost at most
2ε, 2ε and 3ε. The code of `Words.lean` permits insertions of any cyclic
rotation of a signed relator or its inverse, followed by free reduction.

The 120 words and Gram matrix G come from [the 269/1000 certificate](../root269.tsv).
The first twelve words are reordered as positives followed by inverses.
Let N = 2000000. In the upper left 120 by 120 block set

    Cᵢⱼ = Gᵢⱼ − N [i,j < 12] + 538000 [i = j < 6].

An extra row and column at the identity make the row sums vanish. The packed
witness in `Table.lean` specifies each resulting integer coefficient, a word
representative, an insertion path, pointers to the next and previous cells,
and a telescoping potential. No claim of a normal form in the presented group
is needed. The finite checks in `Check.lean` prove all of the following.

* C is symmetric and every row sums to zero.
* All 121² cells are permuted, the permutation preserves representatives, and
  C at each cell is the potential there minus the potential at the next cell.
* Every nonzero coefficient has a valid word path of at most three insertions.
* An integer matrix H satisfies
  |(HHᵀ)ᵢⱼ + 120·2²⁶ [i = j] − 2²⁸Gᵢⱼ| ≤ 2²⁶ for all 120² entries.

The first three facts give exact coefficient cancellation. The theorem
`certificate_cancel` proves an integer sum is zero for each representative.
For the fourth, the positive part HHᵀ is an explicit square. The remaining
entrywise errors are bounded by the diagonal margin using the polarization
inequality 2|B(x,y)| ≤ B(x,x)+B(y,y) for any symmetric positive real pairing B.
This proves `certificate_psd`, in particular positivity on every family of
vectors. The margin equals exactly 120 times the entrywise allowance.
The computation of H as a rounded square root of G − 30I scaled by 16384
is untrusted and its method of generation is irrelevant to this proof.

`Form.lean` subtracts the identity vector throughout the residual form and
expands the two correction terms in C. For an invariant orbit `v` in such
a pairing, `exact_gap` gives

    (269/1000) ∑ⱼ B(v(sⱼ)−v(1), v(sⱼ)−v(1)) ≤ B(Δv, Δv),

where Δv = ∑ⱼ (2v(1)−v(sⱼ)−v(sⱼ⁻¹)). This is the quadratic form in
[KAZHDAN §2](../KAZHDAN.md). The input laws here are only the unsigned ones.

## Quantitative paths and finite matrices

For an invariant orbit whose scalar coefficient is K-Lipschitz, the additive
errors in the same inequality are as follows.

| Hypothesis | Weighted total as an integer | Additive error | Theorem |
|---|---:|---:|---|
| 36 signed laws | 1211873520 | (15148419/25000) K ε | `orbit_gap` |
| 18 unsigned laws | 1782856768 | (27857137/31250) K ε | `unsigned_orbit_gap` |

The word generator picks representatives to minimize the absolute-coefficient
weighted signed path lengths within the local finite search. It can visit words
of length five. The kernel verifies the resulting paths and the complete integer
totals. Optimality of that search is irrelevant to the bounds.

For the conjugation action on X, `HS.lean` and `Conjugate.lean` show
K = 2‖X‖² with the operator norm. Thus even under the eighteen unsigned laws
the contraction bound is at most 2048 ε. `unsigned_markov_gap` states

    (269/24000) E(X) ≤ q(X−M(X)) + (27857137/9000000) ‖X‖² ε,

where q is squared normalized Hilbert–Schmidt norm, E is the sum of the six
squared displacements divided by 24, and M is the lazy conjugation average.
This holds for all finite dimensions and arbitrary X. The bridge to
`AltPort.FiniteMatrixWeakGap` on contractions is `shear_weak_gap_sharp`,
or `shear_weak_gap` with the simpler error 4 ε.

## Heat estimates

See [HEAT.md](HEAT.md) for the exact interfaces. The heat files import
the local [ALT port](../AltPort/README.md), especially
`FiniteUCPWeakGapHeat`. They apply to an arbitrary finite tuple U with
weak-gap parameter λ ≥ 1/512 and error ε ≥ 0. If b and b′ denote the
energies before and after a step and d its length, the energy drop gives
d² ≤ b − b′, and the gap gives √b ≤ 23(d+√ε). Factoring the drop gives

    d ≤ 46(√b − √b′) + √ε.

The telescope in `heat_path` retains the negative final term. For
0 < β ≤ 2⁻¹⁰⁰, ε ≤ β¹⁶ and λ ≤ 1 the single schedule
m = ⌈4096 log(1/β)⌉ has both m√ε and the terminal square root of the energy
at most s = (β/2²⁰)², uniformly on contractions. `heat_control_sharp` gives
`FiniteUCPDefectControl` with κ = 1/2116 and tolerance s. The coarser
`heat_control` uses κ = 1/4096. `heat_control_of_energy` accepts any iteration
length meeting those two numerical bounds. `shear_heat` gives the direct
six-shear specialization assuming 4 ε ≤ β¹⁶.

These results supply the shear and smoothing steps of [FINITE2 §2](../FINITE2.md).
Combining the two families of generators and reconstructing a matrix algebra
are separate steps outside this package.

## Reproduction

Run `bash scratch/connes/RootSOS/replay.sh` at the checkout root. It uses
one four-gigabyte, one-core build job with Lean 4.28 and a fresh private
cache. The only prerequisite objects beyond the existing project are
`Round`, `AltStatement`, `AltMarkov` in ../p2cache and the modules below
`AltPort.FiniteUCPWeakGapHeat` in ../AltPort/cache. The Lean data are already
included. Run `python3 -B verify.py` within this directory to compare all
fourteen generated files to a fresh in-memory generation. The hashes and
exact integer totals are recorded in [the generator log](logs/generators.log).
To regenerate the files on disk, run `python3 -B data.py` and
`python3 -B checks.py` from this directory, using the standard library and
the local `factor.tsv`. Optional `data.py --round` recomputes that integer
witness using NumPy. All numerical decisions in Lean use kernel reduction.
Files Batch00 through Batch09 keep the memory usage bounded by splitting
the direct checks into factors and rows. `STATUS.md` records the build logs.

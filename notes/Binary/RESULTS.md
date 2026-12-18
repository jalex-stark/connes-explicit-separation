# Bounds for games with small alphabets

Verified in Lean 4.28 on 17 December 2026. The motivation is the discussion
of perfect binary games in
[the local introduction](../arxiv/2612.09484/sections/introduction_refined.tex),
lines 256–266, which refers to Yu and Zhi. The following proof is a
direct argument using the trusted model. It makes no assumption about
attainment of a supremum or projectivity of a measurement.

## Theorems

Import `scratch.connes.Binary.Main`. The namespace is `MIPStar.Connes.Binary`.
All statements concern the trusted [game definitions](../../../LeanMipstar/Game/Defs.lean).
The import closure outside this package consists only of Mathlib and
the trusted Game.Defs and Game.Basic modules.

| Lean declaration | Verified conclusion |
| --- | --- |
| `singleton` | Equality of all three values at every score when one of the four sets has cardinality at most one |
| `binary_gap` | A deterministic winner or an explicit commuting gap, with at most two answers on each side |
| `binary_perfect` | A deterministic strategy with score one if in addition the commuting value is one |
| `binary` | In that case the classical and finite-dimensional values are both one |
| `questions_left` | A deterministic winner or an explicit commuting gap with at most two Alice questions |
| `questions_right` | The corresponding result for Bob |
| `necessary` | If the commuting value is one and the finite-dimensional value is smaller, both question counts are at least three, both answer counts are at least two, and at least one answer count is at least three |

The general forms `small_answers` and `small_questions` allow arbitrary
nonnegative real weights with the reciprocal bound below. The predicates
`Budget`, `Perfect` and `Forbidden` are defined in [Base.lean](Base.lean).

## Model and margins

Question sets X and Y and answer sets A and B are finite and independent.
Weights may vanish. A forbidden event is a losing tuple for a question
pair of strictly positive normalized weight. For each event its charge is
its probability times that normalized weight if it loses, and zero otherwise.
The sum of all charges is at most L, where L is one minus the winning
probability. Let W ≥ 1 be such that W times each positive normalized weight
is at least one. For integer weights take W = max(1, total weight). Each
forbidden probability is at most W times its charge.

| Restriction | Result if no deterministic strategy wins perfectly |
| --- | --- |
| At most one question or answer for either prover | All three values coincide and are ≤ 1 − 1/W |
| Two answers per prover | Commuting value ≤ 1 − 1/(8 N W) for N = max(1, 2(card X + card Y)) |
| Two Alice questions | Commuting value ≤ 1 − 1/(2 m² W) for m = max(1, card A) |
| Two Bob questions | The same with m = max(1, card B) |

Empty question, answer and weight supports are part of these statements.
Singleton cases follow by a direct comparison of any commuting score
with deterministic scores. Alice's answer distribution is independent
of Bob's question. When Alice has only one question, or only one answer,
the joint correlation is independent of Alice's question. For fixed
Alice answer a, choose Bob's reply to each y maximizing the sum of the
winning weights over Alice's questions. Averaging these deterministic
scores with Alice's marginal bounds the commuting score.

## Two answers

Each question has two literals i and i* linked by complementation.
A forbidden event (i, j*) adds the implications i → j and j* → i*.
Set R(i) equal to the set of literals reachable from i. If no i and i*
are mutually reachable, all R(i) differ from R(i*). Choose a linear
extension of the inclusion order on sets. Declare i true exactly when
R(i) precedes R(i*) strictly. This truth assignment respects every
implication, so it gives a deterministic strategy winning on the
entire support.

For each commuting strategy with state ψ and effects Pᵢ, write

    uᵢ = Pᵢψ,   pᵢ = Re⟨uᵢ,ψ⟩,   dᵢ = Re⟨uᵢ,uᵢ*⟩,
    Eᵢⱼ = ‖uᵢ − uⱼ‖² + dᵢ + dⱼ.

Positivity of Pᵢ(I−Pᵢ) gives dᵢ ≥ 0 even for general POVMs. The two
vectors for a complementary pair sum to ψ, so Eᵢᵢ* ≥ 1/2. On each edge,

    Eᵢⱼ = pⱼ − pᵢ + 2 Re⟨uᵢ,uⱼ*⟩ ≤ pⱼ − pᵢ + 2W ℓᵢ,

where ℓᵢ is the charge incident to i. Summing ℓ over all literals
gives at most 2L. Choose simple directed paths between any two
distinct mutually reachable complementary literals. For a path of
n edges from i to j with source set S, induction proves

    Eᵢⱼ ≤ n (pⱼ − pᵢ + 2W ∑ₛ∈S ℓₛ).

The induction uses n Eᵢₖ ≤ (n+1)(Eᵢⱼ + n Eⱼₖ), obtained by expanding
the squared triangle inequality. Distinct source literals give n ≤ N
and ∑ₛ∈S ℓₛ ≤ 2L. Adding both orientations gives 1 ≤ 8 N W L.

## Two questions

Take Alice questions 0 and 1. If a deterministic perfect strategy
does not exist and the total weight is positive, every pair of Alice
answers a,c has some Bob question y for which each reply b is
forbidden with at least one of (0,a) and (1,c).

For any commuting strategy let u = A₀ₐ ψ and v = A₁꜀ ψ.
For each Bob effect B on y and α > 0, its positivity on αu − v gives

    2α Re⟨u,Bv⟩ ≤ α² Re⟨u,Bu⟩ + Re⟨v,Bv⟩.

The same bound holds with α² on the other term. Commutation and
positivity of A(I−A)B bound each quadratic form by the joint probability.
Use the coefficient α² on a forbidden side and sum over b. With ℓ as
the total charge incident to the indicated Alice event, and p the
corresponding marginal, this gives

    2α Re⟨u,v⟩ ≤ α² W (ℓ₀ₐ + ℓ₁꜀) + p₀ₐ + p₁꜀.

Summing over a,c and using ∑ A₀ₐ = ∑ A₁꜀ = I gives

    2α ≤ α² W m L + 2m.

Take α = 2m to get 1 ≤ 2m² W L. This estimate and the two-answer
estimate hold uniformly in the Hilbert space. The upper bounds for
the suprema therefore require no compactness result.


## Verification

[Audit.lean](Audit.lean) prints theorem types and foundational
dependencies. The [clean rebuild](logs/20261217T075638-verify.log),
job 1217-71bb, verified all twelve files in 2m24s with 0.9 GB peak.
Each headline theorem depends on just `propext`, `Classical.choice`
and `Quot.sound`.

Run [verify.sh](verify.sh) from the project root. After that job
finishes, run [replay.sh](replay.sh) with the freshly generated
`scratch/connes/Binary/check-*` directory as its argument.

The [independent replay](../Thom/logs/replay20261217T075904588548/replay.log),
job 1217-8ee8, checked eight roots from the clean build.
[The graph](../Thom/logs/replay20261217T075904588548/route.jsonl.gz)
contains 53,112 reachable declarations. A fresh kernel started with
Mathlib alone and rechecked the 296 project declarations including
213 theorems. Its only project objects outside this package were from
Game.Defs and Game.Basic. All types and bodies matched. The combined
foundational dependencies were `propext`, `Quot.sound`, `Classical.choice`.

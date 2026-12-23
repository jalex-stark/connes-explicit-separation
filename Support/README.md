# Mathlib support

These files provide elementary lemmas for the matrix analysis. They import
Mathlib only. The names in `MIPStar.Connes.MatrixKit` and the re-exports under
`MIPStar.Connes.AltPort` preserve the analysis interface used by the games.
The statements and the definitions that fix their meaning come from the
existing interface, itself based on [Gao, Yu and Zhi's formalization](../third_party/gao-yu-zhi/README.md).

## Finite families

`Finite.lean` replaces the proofs in `GaoYuZhi/MatrixKit/Finite.lean` at
revision `a25633d`. That path now only re-exports names. The new proofs use
Mathlib's tuple sort and the cardinalities of strict intervals for the median,
representatives selected on the quotient for minimum-weight classes, the
first terminal iterate of a chosen successor for bounded paths, and maximality
under inclusion for matchings. A single diagonal averaging identity handles
both inner products and the matrix application in
[`Connes/MatrixSupport/Signs.lean`](../Connes/MatrixSupport/Signs.lean).
For the root mean square bound, multiply the pointwise estimate by the
nonnegative left side and use Cauchy–Schwarz twice.

The replacement was written by an AI agent from extracted signatures,
definition conventions and Mathlib. The agent had seen the opening part of
the former proof of the median lemma, which used an extremal threshold, and
some linter excerpts from that module. The order-statistic proof here does
not use that argument. The statement of each sign-flip rule and the three
matrix applications also refer to the interfaces of Gao, Yu and Zhi's
`FiniteRandomSigns` and `MatrixSignPinchingContraction`.
That code is under the MIT License; see [the third-party notes](../third_party/gao-yu-zhi/README.md).

## Matrix geometry

`HilbertSchmidt.lean` and `Operator.lean` replace the proofs in
`GaoYuZhi/MatrixKit/Basic.lean` at revision `a25633d`. An AI agent used
the extracted statements, definition conventions and exports of that module
and wrote the proofs from Mathlib without consulting its proof bodies. The
shim preserves the scoped instance and exports. Short applications of
Mathlib facts may naturally coincide.

A single rectangular Hilbert–Schmidt norm is compared to the Frobenius norm,
including at reference rank zero. Products are estimated by comparing Gram
matrices in the Loewner order. The normalized matrix Hilbert space then
gives a complex trace pairing bound. For a projection `F`, right multiplication
by the reflection `2F - 1` carries `C = UF - FU` to a matrix `K` of the
same Hilbert–Schmidt norm with `KF - FK = C`. Cyclicity reduces the
commutator estimate to this pairing bound. This argument also gives a
version without self-adjointness assumptions on the two outer factors.

## Truncation, pairings and overlap

`Contraction.lean`, `Pairings.lean` and `ProjectionOrder.lean` provide 32 of
the 38 public declarations in `GaoYuZhi/MatrixKit/Extras.lean` at
`a25633d`. The code uses the
statements and defining conventions from that module. The proofs were
written by an AI agent from extracted signatures and Mathlib, without
consulting the former proofs. The six adapters in `Extras.lean` continue
to depend on results or definitions from the analysis interface.

For norm truncation the scalar identity is exact. The new Gram eigenvalue
is the smaller of the old eigenvalue and the square of the target norm.
The matrix square-root comparison specializes Mathlib's
`CFC.monotone_sqrt`. The projection overlap estimate follows from trace
monotonicity, and the unitary commutator formula follows by applying the
real and imaginary part decomposition to a conjugation difference.

## Projection geometry

The `Projection*.lean` modules supply 110 of the 111 public declarations in
`GaoYuZhi/MatrixKit/Projections.lean` at `a25633d`. The only adapter left
in that module sums a block-column norm identity using the Markov weights.
The three rank comparisons formerly in `Extras.lean` also live in
`ProjectionOrder.lean`.

An AI agent worked from extracted signatures and definition conventions,
including the entries of the chosen projection frame and block unitary.
While extracting a signature containing a named argument the agent also saw
one elementary diagonal-product rewrite in the former proof of block-label
orthogonality. The replacement uses the action on rows. These files retain
the original type parameters and namespace for compatibility, so short
definitions and standard library invocations may coincide.

* `ProjectionOrder` derives rank and trace from the spectrum of an
  idempotent. `ProjectionFrame` proves that the nonzero eigenvectors span
  the given projection by comparing ranks. `ProjectionSupport` applies the
  functional calculus on a finite spectrum.
* `ProjectionDistance` bounds compression loss by splitting the discarded
  entries into orthogonal parts. `ProjectionFamilies` selects a maximal
  family by maximizing the rank of its sum.
* `ProjectionPositive` obtains a maximizing projection for the trace of
  the positive part. `ProjectionExpectation` tests against the negative
  part to prove positivity of the trace projection. Applying positivity to
  the Gram matrix of the residual gives the operator-norm bound.
* `ProjectionCorners`, `ProjectionPinching` and `ProjectionColumn` handle
  sums of disjoint corners, pinching and block-diagonal actions.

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

The replacement was written by a Codex agent from extracted signatures,
definition conventions and Mathlib. The session had seen the opening part of
the former proof of the median lemma, which used an extremal threshold, and
some linter excerpts from that module. The order-statistic proof here does
not use that argument. The statement of each sign-flip rule and the three
matrix applications also refer to the interfaces of Gao, Yu and Zhi's
`FiniteRandomSigns` and `MatrixSignPinchingContraction`. The rewrite makes
no claim about permission to redistribute any upstream material.

## Matrix geometry

`HilbertSchmidt.lean` and `Operator.lean` replace the proofs in
`GaoYuZhi/MatrixKit/Basic.lean` at revision `a25633d`. A Codex agent used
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

`Contraction.lean` and `Pairings.lean` provide 29 of the 38 public declarations
in `GaoYuZhi/MatrixKit/Extras.lean` at `a25633d`. The code uses the
statements and defining conventions from that module. The proofs were
written by a Codex agent from extracted signatures and Mathlib, without
consulting the former proofs. The nine adapters in `Extras.lean` continue
to depend on results or definitions from the analysis interface.

For norm truncation the scalar identity is exact. The new Gram eigenvalue
is the smaller of the old eigenvalue and the square of the target norm.
The matrix square-root comparison specializes Mathlib's
`CFC.monotone_sqrt`. The projection overlap estimate follows from trace
monotonicity, and the unitary commutator formula follows by applying the
real and imaginary part decomposition to a conjugation difference.

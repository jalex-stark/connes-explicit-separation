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

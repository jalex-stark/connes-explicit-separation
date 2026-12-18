module

public import ThomGame.Analysis.FiniteUCPProjectionImprovement
public import ThomGame.Analysis.FiniteUCPWeakGapHeat
public import ThomGame.Analysis.MatrixALTIntertwiningDefect
public import ThomGame.Analysis.MatrixALTLemma4_2
public import ThomGame.Analysis.MatrixALTUnitOrZeroBound
public import ThomGame.Analysis.MatrixCommonSpectralCut
public import ThomGame.Analysis.MatrixCompletedExpectationError
public import ThomGame.Analysis.MatrixNonzeroScalarPartition
public import ThomGame.Analysis.MatrixSignPinchingContraction
public import ThomGame.Analysis.MatrixUnitCompletionExpectation

/-!
# Matrix analysis from Gao, Yu and Zhi

This is the sole import boundary to the pinned `thom_game` dependency.
See the manifest for the exact revision. The nonlocal game proofs use
`ThomGame.Analysis` for matrix norms, finite Markov estimates, spectral
rounding, projection improvement, orthogonal selection, rectangle bounds
and matrix units. We use Mathlib's projection order and map lemmas directly.
-/

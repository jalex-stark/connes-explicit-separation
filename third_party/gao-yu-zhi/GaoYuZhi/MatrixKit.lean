/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit.Basic
public import GaoYuZhi.MatrixKit.Finite
public import GaoYuZhi.MatrixKit.Markov
public import GaoYuZhi.MatrixKit.Projections
public import GaoYuZhi.MatrixKit.Spectral
public import GaoYuZhi.MatrixKit.Polar

/-!
# MatrixKit

Mathlib-native matrix analysis library replacing the elementary matrix,
Markov, projection, spectral-cut, coarea, and polar-decomposition foundations
previously imported from `AltPort/`.
-/

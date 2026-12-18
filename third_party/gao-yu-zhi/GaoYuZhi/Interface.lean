/-
The single point of contact between this project and the third-party code in
this directory.

Everything under `GaoYuZhi/` except this file and `GaoYuZhi/MatrixKit*` is a
port, to Lean 4.28 and Mathlib v4.28.0, of files from

  Minbo Gao, Tianshi Yu and Lihong Zhi,
  explicit-linear-system-game-formalization
  https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
  commit 714041680d5a7125d0f475d63241e433fce65713

The mathematics and the original Lean proofs are theirs.  `GaoYuZhi/MatrixKit`
is a matrix-analysis support library that an AI agent rewrote against Mathlib
with their code in view; it shares many lines with their files and is treated
here as derived from their work.  No module of the `Connes` library imports any
`GaoYuZhi` module other than this one.  See `../README.md` for what is used and
for the licence position.
-/
module

public import GaoYuZhi.FiniteUCPProjectionImprovement
public import GaoYuZhi.MatrixALTCompressedExpansion
public import GaoYuZhi.MatrixALTDiagonalSpectrum
public import GaoYuZhi.MatrixALTLemma4_2
public import GaoYuZhi.MatrixALTTerminalCoverage
public import GaoYuZhi.MatrixALTUnitOrZeroBound
public import GaoYuZhi.MatrixKit
public import GaoYuZhi.MatrixKit.BimoduleUnits
public import GaoYuZhi.MatrixKit.ThresholdPolar

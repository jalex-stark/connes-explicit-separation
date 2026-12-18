module

public import GaoYuZhi.Interface

/-!
# GyzInterface: the boundary to the third-party code

`GaoYuZhi.Interface` (in `third_party/gao-yu-zhi/`) is the only third-party
module that the `Connes` library imports; this file re-exports it and records
what is used.

The third-party directory has two parts.

* 89 modules ported from the Lean development of Gao, Yu and Zhi
  (see `third_party/gao-yu-zhi/README.md` for the upstream repository and the
  pinned commit).  The results taken from them fall into four blocks:

  1. Resolvent coverage and spectral rounding:
     `matrixPositiveResolvent`, `matrixProjectionResolventDifference`,
     `matrixResolventDifferenceFamily`, `matrixResolventSpectralProjection`,
     `matrixResolvent_integrated_family`,
     `matrixResolventDifferenceFamily_energy_fin_sum_le`,
     `exists_matrixResolventRounding_energy_le`,
     `matrixResolventSpectralProjection_rounding_gamma_le`,
     `matrixResolventSpectralProjection_weighted_gamma_le`,
     `matrixExtendFiniteFamily`, `matrixDiagonalDouble`, `matrixUnitaryDouble`.

  2. Projection improvement and the ALT orthogonal selection:
     `MatrixProjectionImprovement`,
     `exists_finiteUCPProjection_improvement_of_not_bad`,
     `MatrixALTSelectionCandidate`, `exists_matrixALTSelection_family`,
     `matrixALTSelection_compression_expansion`, `matrixALT_terminal_coverage`,
     `matrixFiniteTrajectory_partialSum`,
     `matrixProjectionImprovement_rank_lt_twice`.

  3. Pruning and ALT Lemma 4.2: `exists_matrixPartition_ALT_lemma4_2`.

  4. ALT high-line rectangles and class matrix units:
     `matrixScalarMixingError_diagonal_eigenvalue`,
     `matrixUCP_rectangular_moment_bounds`, `matrixALTTruncation`,
     `matrixALTTruncationContraction`, `exists_matrixALT_class_matrix_units`,
     `matrixUCP_unit_or_zero_projection_bound`.

* `GaoYuZhi.MatrixKit` (11 modules): matrix, Hilbert-Schmidt, Markov/UCP,
  projection, spectral, polar, threshold-polar, Cheeger and bimodule-unit
  support lemmas. The original MatrixKit was written with the Gao–Yu–Zhi
  proofs in view and is treated as derived from their work. Four modules
  now act as compatibility layers for proofs in `Support/` using only Mathlib.
  See `Support/README.md` for the scope of these replacements. The games
  also use the lemmas in `Connes/MatrixSupport/` over this interface.
-/

@[expose] public section
namespace MIPStar.Connes.GyzInterface

end MIPStar.Connes.GyzInterface

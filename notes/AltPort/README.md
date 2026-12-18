# Gao–Yu–Zhi analysis replay on Lean 4.28

This is a private compatibility port of analysis proofs in Gao–Yu–Zhi's
`explicit-linear-system-game-formalization`, at commit
`714041680d5a7125d0f475d63241e433fce65713`. The original formalization and
the argument being replayed are theirs. The internality theorem is the
matrix-ultraproduct conclusion of Alekseev–Liu–Thom. This directory adapts the
proofs for the host project's Lean and mathlib 4.28.0. GYZ's pinned toolchain
was Lean 4.35.0-rc3. All upstream-derived files retain their source path and
revision. The original files and archive in `../p2refs` are read-only inputs.

## Interface

Use `open MIPStar.Connes.AltPort`. When writing the type of a completely
positive map, also use

```lean
open scoped MIPStar.Connes.AltPort.CPCompat Matrix.Norms.L2Operator
open scoped MatrixOrder ComplexOrder CStarAlgebra
```

The module prefix is
`scratch.connes.AltPort.` in each row. See `STATUS.md` and `logs/state.txt` for
the actual state of checking.

| Module | Declaration | Conclusion and hypotheses |
|---|---|---|
| MatrixCommonSpectralCut | `exists_common_matrixSpectralCut` | Given a Hermitian matrix of unnormalized HS norm one and total error at most positive K, one nonzero spectral projection bounds all generator commutators and relation errors. |
| MatrixALTInternality | `exists_matrixALT_internal_relative_commutant` | Given positive coordinate dimensions, a nonempty tuple of actual coordinate unitaries, a free ultrafilter on ℕ and the Hilbert-space spectral gap in the quotient, the relative commutant is internal, with equality of trace expectations. |
| FiniteUCPWeakGapHeat | `finiteUCP_weakGap_defectControl` | A weak gap on contractions supplies the heat-map defect inequalities for κ = λ²/4 if both displayed smoothing bounds hold. |
| FiniteUCPReconstruction | `exists_finiteUCP_ALT_algebra` | Finite reconstruction with the complete explicit hypotheses on the scalar parameters. |
| FiniteUCPExplicitParameters | `exists_finiteUCP_ALT_algebra_explicit` | For κ in [2⁻²⁰, 1] and a trace-preserving completely positive map satisfying `FiniteUCPDefectControl` with `β ≤ 2^(-(2^40000))`, the reconstructed algebra satisfies both distance and energy estimates with additive tolerance 10⁻⁴⁰. |

The finite threshold is exactly `(1 / 2 : ℝ) ^ (2 ^ 40000 : ℕ)`.
`FiniteUCPDefectControl` requires nonnegative β and both inequalities for every
operator-norm contraction. Application to a specific game must construct and
verify this input. The ultraproduct theorem uses `MatrixMarkovSpectralGap` on
the orthogonal complement of the trace closure of the relative commutant.
The interface to arbitrary bounded lifts is separate from this package.

## What the proofs establish

For a tuple U of h unitaries, write E for `matrixCoordinateEnergy U`. This
is the sum of squared commutator norms divided by 4h. The Hilbert–Schmidt
norm uses trace divided by the original dimension d. The rectangular
convention is explicit in the argument of `rectHSNorm`. Use d for this
normalization and 1 for the ordinary Frobenius norm in the common-cut lemma.

* `MatrixMarkovSpectralGap` uses 0 < κ < 1 and a quadratic lower bound for
  I − T on the specified orthogonal complement. The proof bounds the distance
  from Tʲ to the relative-commutant projection by (1 − κ)ʲ. Theorem 4.3 and
  Corollary 5.1 in the port give the coordinate decomposition and the
  asymptotic estimates. `MatrixALTInternality` transfers these estimates to
  equality of the two conditional expectations, then equality of their ranges.
* In the finite theorem the input comparison is
  ‖X − Φ(X)‖₂ ≤ κ⁻¹ᐟ² √E(X) + β and √E(Φ(X)) ≤ β on contractions.
  `FiniteUCPWeakGapHeat` supplies an instance for a heat power under its
  separate weak-gap and smoothing hypotheses. The reconstruction also accepts
  other trace-preserving completely positive maps with the stated control.
  Its output is a unital star subalgebra A. For the explicit parameters, every
  contraction satisfies ‖X − Π_A(X)‖₂ ≤ 2κ⁻¹ᐟ² √E(X) + 10⁻⁴⁰. Every contraction
  in A satisfies √E(X) ≤ 10⁻⁴⁰. The cutoff on β remains double exponential.
* The private package in `../Cover` uses sublemmas from this port to develop
  the separate finite argument of FINITE2. Its smaller exponents do not
  follow from simply substituting constants into the explicit GYZ theorem.

## Replay and audit

Run these commands from the project root. The shell script wraps one serial
sequence of Lean checks in a single heavy job, uses the project's Lake environment,
and stores its objects and logs only within this package.

```sh
export PATH="$HOME/.elan/bin:$PATH"
d=scratch/connes/AltPort
"$d/check.sh" Audit
python3 -B "$d/verify.py" --checked
```

The include path for a consumer checked in the same Lake environment is

```sh
export LEAN_PATH="$PWD/scratch/connes/AltPort/cache:$PWD/scratch/connes/p2cache:$LEAN_PATH"
```

The script passes `-j1 -s 65536` and a package-local `-o` to Lean. Per-module logs
are under `logs`. The serial runner checks that dependencies are current and
retries a module after its source or any dependency changes. The job log includes
the heavy ID, start times, exit statuses, and elapsed times. The final
`Audit.lean` prints the precise Lean signatures and axiom dependencies.
`verify.py --checked` verifies that those reports contain only the three standard
axioms and records checksums of the Lean sources in `checked.sha256`.

## Attribution and reproducibility

The upstream archive SHA-256 is
`c1670e9cf8c2ad27eae66f662103a0c3854519c5b71cce20e54624b960924eb2`.
`port.py` traces the import closure of the target modules through 396 files in
`ThomGame/Analysis`. It relocates their namespaces and import paths and maps
seven moved mathlib imports. `upstream.sha256` records the original hashes.
`compatibility.patch` includes every further change to those files after the
mechanical transformation. During development, run `python3 -B "$d/port.py" diff`
after editing ported files. `verify.py` replays that patch against the baseline
inside a private temporary directory and compares the result byte-for-byte.
It checks the eight complete endpoint and intermediate declarations against the pinned text.
It also checks the other theorem headers up to the first assignment modulo
whitespace and specific substitutions for weak operators, fixed-point spaces,
restrictions, and an explicit block dimension. These text checks complement Lean's type and proof checking.

## Local additions

* `SpectralProjectionCore` contains the part of GYZ's `MatrixSpectralCut` independent
  of Markov energy. This lets the common spectral cut import just that part.
* `WOTCompat` puts operator multiplication and the adjoint on mathlib's weak
  operator topology type copy. It proves continuity of the adjoint and separate
  continuity of multiplication by matrix coefficients. Two successive closure
  arguments give the star-subalgebra closure without assuming joint continuity.
* `NegativePartCompat` proves stability of closed star subalgebras under taking the
  negative part using the subtype map and real functional calculus.
* `SubalgebraOrderCompat` derives the inherited star order by constructing the
  positive square root in the closed subalgebra.
* `MatrixCPCompat` bundles the existing operator norm and C-star structures for
  mathlib's completely positive map type in a dedicated scope. The related
  `MatrixIndexCompat` works on arbitrary finite index types for real functional
  calculus and the Löwner order estimates.
* `ProjectionOrder` proves projection order is equivalent to multiplication
  on the left or right, using the zero-Gram test for matrices.
* `RestrictCompat` restricts a continuous endomorphism to an invariant submodule.
* Other small backports appear next to their call sites. They cover extension to
  the completion by the dense embedding, naturality of real and imaginary parts,
  unitary conjugation, and changes in mathlib lemma names or argument order.

module

public import LeanMipstar.QInfo.Helstrom

@[expose] public section
/-!
# Normalized real trace estimates for the matrix approximation obstruction

We use the real part of the normalized trace, so all estimates below
already apply to the real parts of moments. The application is the
Connes embedding consequence of `\label{thm:separation}`.
-/

namespace MIPStar.Microstate

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

/-- Square matrices acting on a finite set of coordinates. -/
abbrev Mat (I : Type) := Matrix I I ℂ

variable {I : Type} [Fintype I]

/-- Real part of the normalized trace. -/
def tr (X : Mat I) : ℝ := X.trace.re / (Fintype.card I : ℝ)

theorem tr_zero : tr (0 : Mat I) = 0 := by simp [tr]

theorem tr_one [DecidableEq I] [Nonempty I] : tr (1 : Mat I) = 1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [tr, hn]

theorem tr_add (X Y : Mat I) : tr (X + Y) = tr X + tr Y := by
  simp [tr, add_div]

theorem tr_sub (X Y : Mat I) : tr (X - Y) = tr X - tr Y := by
  simp [tr, sub_div]

theorem tr_smul (r : ℝ) (X : Mat I) : tr (r • X) = r * tr X := by
  simp [tr, Complex.real_smul, mul_div_assoc]

theorem tr_sum {A : Type} [Fintype A] (X : A → Mat I) :
    tr (∑ a, X a) = ∑ a, tr (X a) := by
  simp [tr, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]

theorem rotate (X Y : Mat I) : tr (X * Y) = tr (Y * X) := by
  unfold tr
  rw [trace_mul_comm]

theorem cycle (X Y Z : Mat I) : tr (X * Y * Z) = tr (Z * X * Y) := by
  rw [rotate, Matrix.mul_assoc]

theorem tr_pos {X : Mat I} (hx : X.PosSemidef) : 0 ≤ tr X := by
  classical
  exact div_nonneg (QInfo.PosSemidef.trace_re_nonneg hx) (Nat.cast_nonneg _)

theorem prod_pos {X Y : Mat I} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ tr (X * Y) := by
  classical
  exact div_nonneg (Complex.nonneg_iff.mp (QInfo.PosSemidef.trace_mul_nonneg hx hy)).1
    (Nat.cast_nonneg _)

theorem square {X : Mat I} (hx : X.IsHermitian) : (X * X).PosSemidef := by
  simpa only [hx.eq] using posSemidef_self_mul_conjTranspose X

theorem sandwich {X Y : Mat I} (hx : X.IsHermitian) (hy : Y.PosSemidef) :
    (X * Y * X).PosSemidef := by
  simpa only [hx.eq] using hy.mul_mul_conjTranspose_same X

theorem tr_le {X Y : Mat I} (h : X ≤ Y) : tr X ≤ tr Y := by
  have he := tr_pos (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  rwa [tr_sub, sub_nonneg] at he

/-- Hilbert–Schmidt Cauchy–Schwarz for self-adjoint matrices. -/
theorem cauchy {X Y : Mat I} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    tr (X * Y) ^ 2 ≤ tr (X * X) * tr (Y * Y) := by
  have h (r : ℝ) : 0 ≤ tr (X * X) * (r * r) + 2 * tr (X * Y) * r + tr (Y * Y) := by
    have herm : (r • X).IsHermitian := by
      change (r • X)ᴴ = r • X
      rw [conjTranspose_smul, star_trivial, hx.eq]
    have pos := tr_pos (square (herm.add hy))
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, tr_add, tr_smul,
      rotate Y X] at pos
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

end

end MIPStar.Microstate

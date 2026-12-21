import Connes.Cut.Common
import Connes.Cut.Telescope
import GaoYuZhi.Interface

/-! SQUARES §4. Polar compression of every generator to one projection range,
transport of every row through its rectangular orthonormal frame, and the
change from Frobenius norm to normalized Hilbert–Schmidt norm on that range. -/

namespace MIPStar.Connes.Cut

open Crown AltPort Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d n : ℕ} {P : CMatrix d}

/-- Frobenius mass of a projection is the actual dimension of its range. -/
theorem mass_eq_rank (hP : IsStarProjection P) :
    rectHSNorm 1 P ^ 2 = (P.rank : ℝ) := by
  rw [← matrixTraceReal_gram, hP.isSelfAdjoint.isHermitian.eq, hP.isIdempotentElem.eq,
    matrixTraceReal_projection_rank 1 hP, Nat.cast_one, div_one]

theorem rank_ne_zero (hP : IsStarProjection P) (hne : P ≠ 0) : NeZero P.rank := by
  refine ⟨fun he => ?_⟩
  have hm := mass_eq_rank hP
  rw [he, Nat.cast_zero] at hm
  exact hne ((rectHSNorm_eq_zero_iff (by decide : 0 < 1) P).mp (eq_zero_of_pow_eq_zero hm))

end MIPStar.Connes.Cut

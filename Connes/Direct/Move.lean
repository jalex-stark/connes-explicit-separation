import Connes.Direct.Parameters

/-! Adapted from TerminalMove §2. Move the algebra to a common dimension.
The upper bound on the cost of rounding controls both the trace
available for padding and the motion of the intertwiner. -/
namespace MIPStar.Connes.Direct

open Matrix AltPort
open Terminal (Profile Recovered)
open Relax (size pad inclusion scale_le shrink_energy shrink_trace trace_pad
  widen_range widen_pi widen_energy pad_append)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {p : Profile} (hp : Admissible p) {d h m : ℕ} [NeZero d]
include hp

theorem fit {e : CMatrix m} (he : IsStarProjection e)
    (h : matrixTraceReal d e ≤ 1+p.rounding) : e.rank ≤ size d := by
  rw [matrixTraceReal_projection_rank d he] at h
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hh := (div_le_iff₀ hd).mp (h.trans (add_le_add le_rfl hp.spare))
  unfold size Relax.extra
  by_cases h0 : e.rank ≤ d
  · exact h0.trans (Nat.le_add_right ..)
  have hl : (e.rank-d)*2^43 ≤ d := by
    have hge : d ≤ e.rank := le_of_not_ge h0
    have ht : (((e.rank - d) * 2^43 : ℕ) : ℝ) ≤ (d:ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub hge,Nat.cast_pow,Nat.cast_ofNat]
      linarith only [hh,hd]
    exact_mod_cast ht
  have hs := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^43)).mpr hl
  omega

end
end MIPStar.Connes.Direct

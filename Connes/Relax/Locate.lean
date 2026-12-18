module

public import Connes.Relax.Scale

@[expose] public section
/-! The projection cut of Move.Locate at the new error scale. After integer
rounding the same spare dimension covers the excess rank in both algebras. -/
namespace MIPStar.Connes.Relax

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m d h : ℕ}

theorem fit [NeZero d] {e : CMatrix m} (he : IsStarProjection e)
    (h : matrixTraceReal d e ≤ 1+52*(1/2)^82) : e.rank ≤ size d := by
  rw [matrixTraceReal_projection_rank d he] at h
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hh := (div_le_iff₀ hd).mp h
  unfold size extra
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

theorem trace_pad (d : ℕ) [NeZero d] :
    matrixTraceReal d (1 : CMatrix (size d)) ≤ 1 + (1/2)^43 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have he : (extra d : ℝ) * 2^43 ≤ (d : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self d (2^43)
  have trace_id (n : ℕ) : matrixTraceReal d (1 : CMatrix n) = (n : ℝ) / d := by
    simp [matrixTraceReal]
  rw [trace_id, size, Nat.cast_add]
  apply (div_le_iff₀ hd).mpr
  linarith only [he]

#print axioms fit

end
end MIPStar.Connes.Relax

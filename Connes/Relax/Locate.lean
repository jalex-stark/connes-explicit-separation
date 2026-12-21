import Connes.Relax.Scale

/-! The projection cut of Move.Locate at the new error scale. After integer
rounding the same spare dimension covers the excess rank in both algebras. -/
namespace MIPStar.Connes.Relax

open Matrix AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m d h : ℕ}

theorem trace_pad (d : ℕ) [NeZero d] :
    matrixTraceReal d (1 : CMatrix (size d)) ≤ 1 + (1/2)^43 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have he : (extra d : ℝ) * 2^43 ≤ (d : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self d (2^43)
  simp only [matrixTraceReal,Matrix.trace_one,Fintype.card_fin,Complex.natCast_re,
    size,Nat.cast_add,Complex.add_re]
  apply (div_le_iff₀ hd).mpr
  linarith only [he]

end
end MIPStar.Connes.Relax

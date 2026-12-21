import Connes.Direct.Move

/-! Adapted from TerminalRegular §3. A single coefficient on the input energy is
preserved on pushing a contraction through the partial isometry. -/
namespace MIPStar.Connes.Direct

open Matrix AltPort
open Terminal (Profile Recovered Regular contract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m n h : ℕ} {U : Fin h → UnitaryMatrix n} {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} {Z : Matrix (Fin m) (Fin n) ℂ}

variable {p : Profile} (hp : Admissible p)
include hp

theorem loss {P X : CMatrix n} (hP : IsStarProjection P)
    (hc : matrixTraceReal n (1-P) ≤ (1/2)^43+p.lost+p.rounding) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - P*X*P) ≤ p.omitCost := by
  have ht : (normalizedTrace (1-P)).re ≤ (1/2)^43+p.lost+p.rounding := by
    simpa only [matrixTraceReal,normalizedTrace_re] using hc
  apply (matrixProjection_compression_loss _ _ hP hx).trans
  exact Real.sqrt_le_iff.mpr ⟨hp.omitCost,
    (mul_le_mul_of_nonneg_left ht (by norm_num)).trans hp.compression⟩

end
end MIPStar.Connes.Direct

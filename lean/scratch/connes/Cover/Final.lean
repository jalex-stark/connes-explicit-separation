module

public import scratch.connes.Cover.Rounding

/-!
# Quantitative overlapping cover

The input is a finite trace-preserving channel with the two defect bounds.
All conclusions are in the original matrix algebra, with its normalized trace.
-/

@[expose] public section
namespace MIPStar.Connes.Cover

open MIPStar.Connes.AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

/-- FINITE2 selection, resolvent rounding, leakage and half-rank expansion. -/
theorem exists_overlapCover {d h : ℕ} [NeZero d] [NeZero h]
    (U : Fin h → UnitaryMatrix d) (Φ : CMatrix d →CP CMatrix d)
    (htrace : ∀ X, normalizedTrace (Φ X) = normalizedTrace X)
    (hcontrol : FiniteUCPDefectControl U Φ.toLinearMap ((1 / 2 : ℝ) ^ 20) ((1 / 2 : ℝ) ^ 4550)) :
    ∃ n, Nonempty (OverlapCover U n) := by
  obtain ⟨n, _, ⟨a⟩⟩ := exists_selection U Φ htrace hcontrol
  exact ⟨n, a.exists_cover⟩

end MIPStar.Connes.Cover

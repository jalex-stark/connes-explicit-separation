module

public import Connes.FineCut.Reconstruct
public import Connes.FineCut.Layer

@[expose] public section
/-! Two-cut reconstruction at channel tolerance 2⁻³⁷². -/

namespace MIPStar.Connes.FineCut

open ThomGame.Analysis Matrix Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h]

theorem sharp_overlap (U : Fin h → UnitaryMatrix d) {b : ℝ} (g : Crown.Ready U b)
    (hb : b ≤ Crown.tiny 372) : ∃ n, Nonempty (OverlapCover U n) := by
  obtain ⟨Φ,hu,ht,hc⟩ := g
  obtain ⟨c⟩ := channel_of_map Φ hu ht (loosen hc hb)
  obtain ⟨n,⟨a⟩⟩ := make_history c le_rfl
  exact ⟨n,FineCut.cover_of_history a c⟩

theorem sharp (U : Fin h → UnitaryMatrix d) {b : ℝ} (g : Crown.Ready U b)
    (hb : b ≤ Crown.tiny 372) :
    ∃ m, NeZero m ∧ ∃ (W : Fin (h+h) → UnitaryMatrix m) (Y : Matrix (Fin m) (Fin d) ℂ)
      (D : StarSubalgebra ℂ (CMatrix m)), Recovered (h := h) d W D ∧
      IsStarProjection (Yᴴ * Y) ∧ matrixTraceReal d (1 - Yᴴ * Y) ≤ (1/2:ℝ)^54 ∧
      matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2:ℝ)^124 := by
  obtain ⟨_,⟨C⟩⟩ := sharp_overlap U g hb
  exact from_cover C g (hb.trans (Crown.tiny_anti (m := 222) (by decide)))

end MIPStar.Connes.FineCut

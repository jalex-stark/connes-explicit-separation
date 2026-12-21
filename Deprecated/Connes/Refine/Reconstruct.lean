import Connes.Refine.Reconstruct
import Deprecated.Connes.CrownTuned
import Deprecated.Connes.Lines.Main
import Deprecated.Connes.Restack.Final

/-! Declarations formerly in `Connes.Refine.Reconstruct` that no main theorem uses. -/

/-! Finite reconstruction with a channel error of 2⁻⁵²⁰. The channel is
an arbitrary bistochastic CP map satisfying the two uniform inequalities.
No symmetry is assumed and its trace adjoint is constructed internally. -/

namespace MIPStar.Connes.Refine

open AltPort Matrix
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h]

theorem overlap (U : Fin h → UnitaryMatrix d) {b : ℝ} (g : Crown.Ready U b)
    (hb : b ≤ Crown.tiny 520) : ∃ n, Nonempty (OverlapCover U n) := by
  obtain ⟨Φ,hu,ht,hc⟩ := g
  obtain ⟨R,hR,htrace,hcorrect⟩ := Cover.exists_repair_with_trace_budget U Φ ht
    Cover.kappa_pos accuracy_pos (loosen hc hb) exceptional_budget
  obtain ⟨n,⟨a⟩⟩ := history_of_repair U hR htrace hcorrect
  have hv : b ≤ tolerance := hb.trans (Crown.tiny_anti (m := 475) (by decide))
  obtain ⟨c⟩ := channel_of_map Φ hu ht (loosen hc hv)
  exact ⟨n, cover_of_history a c⟩

theorem reconstruct (U : Fin h → UnitaryMatrix d) {b : ℝ} (g : Crown.Ready U b)
    (hb : b ≤ Crown.tiny 520) :
    ∃ m, NeZero m ∧ ∃ (W : Fin (h+h) → UnitaryMatrix m) (Y : Matrix (Fin m) (Fin d) ℂ)
      (D : StarSubalgebra ℂ (CMatrix m)), Recovered (h := h) d W D ∧
      IsStarProjection (Yᴴ * Y) ∧ matrixTraceReal d (1 - Yᴴ * Y) ≤ (1/2:ℝ)^54 ∧
      matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2:ℝ)^124 := by
  obtain ⟨_,⟨C⟩⟩ := overlap U g hb
  exact from_cover C g (hb.trans (Crown.tiny_anti (m := 222) (by decide)))

end MIPStar.Connes.Refine

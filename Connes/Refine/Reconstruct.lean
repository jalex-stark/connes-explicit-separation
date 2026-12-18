module

public import Connes.Refine.Stack
public import Connes.Refine.Cost
public import Connes.TraceDual.Final
public import Connes.Cover.Repair
public import Connes.CrownTuned

@[expose] public section
/-! Finite reconstruction with a channel error of 2⁻⁵²⁰. The channel is
an arbitrary bistochastic CP map satisfying the two uniform inequalities.
No symmetry is assumed and its trace adjoint is constructed internally. -/

namespace MIPStar.Connes.Refine

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h]

omit [NeZero d] [NeZero h] in
theorem loosen {U : Fin h → UnitaryMatrix d}
    {F : CMatrix d →ₗ[ℂ] CMatrix d} {κ b v : ℝ} (g : FiniteUCPDefectControl U F κ b)
    (hb : b ≤ v) : FiniteUCPDefectControl U F κ v :=
  ⟨g.beta_nonneg.trans hb, fun X hx => (g.distance X hx).trans (add_le_add le_rfl hb),
    fun X hx => (g.energy X hx).trans hb⟩

omit [NeZero h] in
theorem channel_of_map {U : Fin h → UnitaryMatrix d} {b : ℝ}
    (Φ : CMatrix d →CP CMatrix d) (hu : Φ 1 = 1)
    (ht : ∀ X, normalizedTrace (Φ X) = normalizedTrace X)
    (hc : FiniteUCPDefectControl U Φ.toLinearMap Cover.kappa b) :
    Nonempty (Channel U b) := by
  obtain ⟨T,hT,hone,htr,hpos⟩ := TraceDual.exists_trace_dual Φ hu ht
  exact ⟨Φ.toLinearMap, T, hT, hu, hone, ht, htr, fun _ hx => map_nonneg Φ hx, hpos, hc⟩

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

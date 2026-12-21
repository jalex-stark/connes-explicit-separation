import Connes.Refine.Stack
import Connes.Refine.Cost
import Connes.TraceDual.Final
import Connes.Cover.Repair
import Connes.CrownTuned

/-! Finite reconstruction with a channel error of 2⁻⁵²⁰. The channel is
an arbitrary bistochastic CP map satisfying the two uniform inequalities.
No symmetry is assumed and its trace adjoint is constructed internally. -/

namespace MIPStar.Connes.Refine

open AltPort Matrix
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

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

end MIPStar.Connes.Refine

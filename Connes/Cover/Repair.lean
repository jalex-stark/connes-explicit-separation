module

public import Connes.Cover.Parameters
public import Connes.GyzInterface

/-!
# Repair outside two exceptional families

Adapted from Gao–Yu–Zhi's FiniteUCPProjectionImprovement at the pin recorded
in AltPort. We retain the exact sum of the two trace bounds, then spend it at
the new dyadic parameters. This permits β = 2⁻⁴⁵⁵⁰ with α = 2⁻³⁰⁰⁰.
-/
@[expose] public section
namespace MIPStar.Connes.Cover

open MIPStar.Connes.AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h]

/-- The two random-sign tests contribute separate quadratic trace losses. -/
theorem exists_repair_with_trace_budget (U : Fin h → UnitaryMatrix d)
    (Φ : CMatrix d →CP CMatrix d) (htrace : ∀ X, normalizedTrace (Φ X) = normalizedTrace X)
    {κ α β : ℝ} (hκ : 0 < κ) (hα : 0 < α)
    (hcontrol : FiniteUCPDefectControl U Φ.toLinearMap κ β)
    (hloss : κ * β ^ 2 / α + 36 * β ^ 2 / α ^ 2 ≤ α) :
    ∃ R : CMatrix d, IsStarProjection R ∧ (normalizedTrace (1 - R)).re ≤ α ∧
      ∀ P, IsStarProjection P → P ≤ R →
        matrixCoordinateEnergy U P ≤ κ * (normalizedTrace P).re / 64 →
        ∃ F, MatrixProjectionImprovement U κ α P F := by
  classical
  obtain ⟨R, hR, ht, _, hex⟩ := exists_matrixProjection_excluding_two
    (FiniteUCPDistanceBad U Φ.toLinearMap κ α) (FiniteUCPEnergyBad U Φ.toLinearMap α)
    (fun _ hp => ⟨hp.1, hp.2.1⟩) (fun _ hp => ⟨hp.1, hp.2.1⟩)
    (κ * β ^ 2 / α) (36 * β ^ 2 / α ^ 2)
    (fun s hs horth => by
      have hb := finiteUCPDistanceBad_family_trace_bound U Φ.toLinearMap κ α β hκ hα hcontrol
        (fun i : s => i.val) (fun i => hs i.val i.prop)
        (fun i j hij => horth i.prop j.prop (fun e => hij (Subtype.ext e)))
      rwa [Finset.sum_coe_sort s (fun p : CMatrix d => (normalizedTrace p).re)] at hb)
    (fun s hs horth => by
      have hb := finiteUCPEnergyBad_family_trace_bound U Φ.toLinearMap κ α β hα hcontrol
        (fun i : s => i.val) (fun i => hs i.val i.prop)
        (fun i j hij => horth i.prop j.prop (fun e => hij (Subtype.ext e)))
      rwa [Finset.sum_coe_sort s (fun p : CMatrix d => (normalizedTrace p).re)] at hb)
  refine ⟨R, hR, ht.trans hloss, ?_⟩
  intro p hp hpr he
  obtain ⟨hD, hE⟩ := hex p hp hpr
  exact exists_finiteUCPProjection_improvement_of_not_bad U Φ htrace κ α hκ hα.le hp hD hE he

end MIPStar.Connes.Cover

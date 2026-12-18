module

public import Connes.Weighted.Project
public import Connes.Weighted.Repeat
public import Connes.Weighted.Weight

@[expose] public section
/-! Quantitative weighted extraction for the signed circuit. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown Matrix FiveSharp
variable {d k : ℕ} [NeZero d]

theorem Corner.project_six {B : Base d} {P : CMatrix d} (h : Corner B P) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Six n, U.Inputs (tiny 5000) (tiny 100) := by
  apply project (B:=B) h.proj h.pos (by decide)
  · exact fun i => (h.moves i).trans (budget_le h.pos.le (by decide))
  · exact h.aux.trans (budget_le h.pos.le (by decide))
  · exact fun j => WeightedNear.mono (h.tests j) (budget_le h.pos.le (by decide))

/-- The six corner letters have high-precision strong tests, including
both centralities of all three lamp pairs, and the prescribed coarser
centralizer and negative tests. -/
theorem extract (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ (1/2:ℝ)^5600) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Six n, U.Inputs ((1/2:ℝ)^5000) ((1/2:ℝ)^100) := by
  obtain ⟨_,h0⟩ := start_of_weight T u v hθ hle hT h hw
  obtain ⟨_,h1⟩ := h0.corner
  exact h1.project_six

#print axioms extract
end MIPStar.Connes.Weighted

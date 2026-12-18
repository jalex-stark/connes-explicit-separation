module

public import Connes.AltStatement

@[expose] public section
/-! Interface to the finite two-algebra theorem, NORMALIZATION.md §6. -/
namespace MIPStar.Connes.Block

open Matrix ConnesALT ConnesRound
open scoped Matrix.Norms.L2Operator

/-- The witness formulation of (8). Both input distances allow arbitrary approximants.
The conclusion provides a contraction, so it can be lifted to a bounded product. -/
def Statement : Prop :=
  ∀ {d : ℕ} [NeZero d] {ι : Type} (A B : StarSubalgebra ℂ (M d))
    (U : ι → unitary (M d)) {r η γ : ℝ}, 0 ≤ r → 0 ≤ η → 0 ≤ γ →
    (∀ i, ∀ b ∈ B, (U i).val * b = b * (U i).val) →
    (∀ i, ∀ a ∈ A, ‖a‖ ≤ 1 → ∃ b ∈ A, q ((U i).val * a * (U i).valᴴ - b) ≤ r^2) →
    (∀ v : unitary (M d), v.val ∈ B → ∃ a ∈ A, q (v.val - a) ≤ η^2) →
    (∀ y : M d, ‖y‖ ≤ 1 → (∀ i, q (bracket (U i).val y) ≤ (4 * (r + 2*η))^2) →
      ∃ b ∈ B, q (y - b) ≤ γ^2) →
    ∀ (i : ι) (a : M d), a ∈ A → ‖a‖ ≤ 1 →
      ∃ b ∈ A, ‖b‖ ≤ 1 ∧ q ((U i).valᴴ * a * (U i).val - b) ≤
        (24 * (r + 2*η) + 4*γ + 4*η)^2

/-- Replace an approximately commuting unitary by one in the exact relative commutant.
This is the finite lifting estimate of NORMALIZATION.md §6.3. -/
def Correction : Prop :=
  ∀ {d : ℕ} [NeZero d] (B : StarSubalgebra ℂ (M d)) (x : unitary (M d))
    {e : ℝ}, 0 ≤ e →
    (∀ b : unitary (M d), b.val ∈ B → q (bracket x.val b.val) ≤ e^2) →
    ∃ V : unitary (M d), (∀ b ∈ B, V.val * b = b * V.val) ∧ q (x.val - V.val) ≤ (2*e)^2

end MIPStar.Connes.Block

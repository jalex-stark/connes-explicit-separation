import Connes.GapFormal.RestoreSlope

/-! costdirections.tex, restoring all directions by interpolation in the slope. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Wire Curve Finset Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F I J : Type} [Field F] {n m : ℕ}
open SumTest


namespace Codes
variable [Fintype F]

/-- Retaining more than 17·18·14 directions suffices without an agreement premise
(sec:directions). -/
theorem restore (S : Finset F) (k : 4284 < #S) (f : Point F → F)
    (h : ∀ s ∈ S, ∀ x, Degree 14 (fun t => f (x+t • direction s))) : Legal f := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 18) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let E : S ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  intro x s
  have p (t : F) := slope_degree (a.trans E) f (fun y i => h _ (a i).prop y) x t
  exact Degree.propagate E (fun d u => f (x+u • direction d)) p
    (by rw [Fintype.card_coe]; exact k) (fun i => h _ i.prop x) s

#print axioms restore
end Codes
end MIPStar.GapFormal.ScalePrice

import Connes.Dinur.BridgeFourier.Incidence
import Mathlib.FieldTheory.Finiteness

/-! The dimension bound in the verifier supplies the required nonempty uniform
surjection space. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Module
open scoped Classical

namespace Onto
variable {K Y W : Type} [Field K] [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

theorem nonempty_finrank [Finite Y] [Finite W] (h : finrank K W ≤ finrank K Y) :
    Nonempty (Onto K Y W) := by
  let i := Fin.castLEEmb h
  let e := (finBasis K Y).equivFun
  let g := (finBasis K W).equivFun
  let r : (Fin (finrank K Y) → K) →ₗ[K] (Fin (finrank K W) → K) :=
    { toFun := fun x j => x (i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro x
    refine ⟨Function.extend i x 0, ?_⟩
    exact funext fun j => i.injective.extend_apply x 0 j
  exact ⟨⟨g.symm.toLinearMap.comp (r.comp e.toLinearMap),
    g.symm.surjective.comp (hr.comp e.surjective)⟩⟩

theorem nonempty_card [Fintype K] [Fintype Y] [Fintype W] (h : Fintype.card W ≤ Fintype.card Y) :
    Nonempty (Onto K Y W) := by
  apply nonempty_finrank
  rw [Module.card_eq_pow_finrank (K := K) (V := W), Module.card_eq_pow_finrank (K := K) (V := Y)] at h
  exact (pow_le_pow_iff_right₀ Fintype.one_lt_card).mp h

end Onto
#print axioms Onto.nonempty_card
end MIPStar.Connes.Dinur.BridgeFourier

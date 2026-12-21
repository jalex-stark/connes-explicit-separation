import Connes.Dinur.BridgeFiber.Domination
import Deprecated.Connes.Dinur.BridgeFiber.Affine

/-! Declarations formerly in `Connes.Dinur.BridgeFiber.Domination` that no main theorem uses. -/

/-! Pointwise density domination and exact normalization of the shift law. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset
open scoped Classical

variable {K V Y W Z : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] [Fintype W]

/-- Condition on rank without ever changing the ambient seed type. -/
theorem seed_domination [Fintype V] [DecidableEq Y] [Fintype (V →ₗ[K] W)]
    (H : V →ₗ[K] Y) (x : V) {g : ℝ} (hg : 0 < g)
    (h : g ≤ 1 - ((Fintype.card W : ℝ) - 1) / (fiber H x).card)
    (s : Seed K V W) : seedLaw H s ≤ fair (Seed K V W) s / g := by
  letI := goodFintype H W
  refine seed_domination_of_fraction H hg ?_ s
  rw [Nat.card_eq_fintype_card]
  exact h.trans (full_fraction_lower H x W)

section Prefix

variable [Fintype Z] [DecidableEq Z]

end Prefix

end MIPStar.Connes.Dinur.BridgeFiber

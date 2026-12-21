import Connes.Dinur.BridgeWalsh.Code
import Deprecated.Connes.Dinur.BridgePath.Extension

/-! Declarations formerly in `Connes.Dinur.BridgeWalsh.Code` that no main theorem uses. -/

/-! Private resampling of unused parts of an independently uniform question. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.BridgePath
open Finset
open scoped Classical

namespace Code
variable {U X Y V : Type} [Fintype U] [Fintype X] [Fintype Y] [Fintype V]

def of_uniform [Nonempty X] (f : U → X)
    (hf : ∀ x, (∑ u, if f u = x then unif u else 0) = unif x) : Code U X where
  read := f
  weight x u := (Fintype.card X : ℝ) * (if f u = x then unif u else 0)
  nn _ _ := mul_nonneg (by positivity) (by split; exact unif_nn _; exact le_rfl)
  total x := by
    rw [← Finset.mul_sum, hf, unif, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  law F := by
    have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.mul_sum, unif]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single (f u)]
    · rw [if_pos rfl, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

end Code
end MIPStar.Connes.Dinur.BridgeWalsh

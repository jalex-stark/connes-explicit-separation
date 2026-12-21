import Connes.Dinur.BridgeFiber.Symmetry
import Mathlib.Data.Finset.Powerset

/-! Uniform sampling of any fixed number of points of a given finite support. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset

/-- Uniform randomness on a finite sample space. -/
def fair (Ω : Type) [Fintype Ω] (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

theorem fair_nonneg {Ω : Type} [Fintype Ω] (o : Ω) : 0 ≤ fair Ω o := by
  unfold fair
  positivity

theorem fair_total (Ω : Type) [Fintype Ω] [Nonempty Ω] : ∑ o, fair Ω o = 1 := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [fair, hn]

variable {I : Type} [DecidableEq I] {S : Finset I} {t : ℕ}

end MIPStar.Connes.Dinur.BridgeFiber

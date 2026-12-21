import Connes.RootSOS.HeatBridge
import Deprecated.Connes.RootSOS.Gap

/-! Declarations formerly in `Connes.RootSOS.HeatBridge` that no main theorem uses. -/

/-! KAZHDAN.md §2 and FINITE2 §2. The normalized trace, lazy average and
commutator energy in the six-shear certificate agree with the ALT port. -/

namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT AltPort Matrix
open scoped Matrix.Norms.L2Operator

variable {d h : ℕ}

/-- The bounded-test estimate, already in the notation of the ALT port. -/
theorem shear_estimate (U : Fin 6 → UnitaryMatrix d) {ε : ℝ}
    (he : 0 ≤ ε) (h : UnsignedLaws U ε) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    269/24000 * matrixCoordinateEnergy U X ≤
      hsNorm (X - matrixLazyMarkov U X)^2 + (27857137/9000000) * ε := by
  rw [port_energy, port_markov, port_hs_sq]
  refine (unsigned_markov_gap U he h X).trans (add_le_add le_rfl ?_)
  have hn : ‖X‖ ≤ 1 := hX
  exact mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_one₀ (norm_nonneg X) hn (n := 2)]) he

#print axioms shear_estimate

end MIPStar.Connes.RootSOS

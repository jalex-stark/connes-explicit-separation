import Connes.Dinur.BridgeHybrid.Consistent

/-! Declarations formerly in `Connes.Dinur.BridgeHybrid.Consistent` that no main theorem uses. -/

/-!
The five-cell consistency estimate. The old test may be any Boolean function
of two coarsened readouts. The actual comparison events can contain additional
failure conditions. Every bound below applies to an arbitrary vector.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath

variable {A B S T ι κ : Type}

namespace Hybrid
variable (D : Hybrid A B S T)

end Hybrid

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype S] [Fintype T]

variable [Fintype A] [Fintype B] [DecidableEq S] [DecidableEq T]
  {c11 c22 c41 c24 c44 : A → B → Bool}

/-- If all five ordinary cells have the same cap, their combined price is
the factor 1 + 4 √2 in the closed trial. -/
theorem consistent_cap (v : ι × κ → ℂ)
    (P1 P2 P4 : Projectors A ι) (Q1 Q2 Q4 : Projectors B κ)
    (D : Hybrid A B S T) (h : D.Checks c11 c22 c41 c24 c44) {e : ℝ}
    (h44 : Real.sqrt (event v P4 Q4 c44) ≤ e)
    (h41 : Real.sqrt (event v P4 Q1 c41) ≤ e)
    (h11 : Real.sqrt (event v P1 Q1 c11) ≤ e)
    (h24 : Real.sqrt (event v P2 Q4 c24) ≤ e)
    (h22 : Real.sqrt (event v P2 Q2 c22) ≤ e) :
    Real.sqrt (event v P1 Q2 D.loss12) ≤ (1 + 4 * Real.sqrt 2) * e := by
  refine (consistent v P1 P2 P4 Q1 Q2 Q4 D h).trans ?_
  have hs := add_le_add (add_le_add (add_le_add h41 h11) h24) h22
  refine (add_le_add h44 (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))).trans_eq ?_
  ring

#print axioms consistent_cap

end MIPStar.Connes.Dinur.BridgeHybrid

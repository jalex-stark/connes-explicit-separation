import Connes.Dinur.BridgeHybrid.Closed
import Deprecated.Connes.Dinur.BridgeHybrid.Consistent

/-! Declarations formerly in `Connes.Dinur.BridgeHybrid.Closed` that no main theorem uses. -/

/-!
The concrete comparison rules used by the closed trial. S and T denote
full strings, X and Y the designated parts, and U and V old answer types.
Every readout can be a function of a larger encoded answer.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin

variable {A B X Y U V S T C : Type}

namespace Closed

variable (D : Closed A B X Y U V S T C) [DecidableEq C]

variable [DecidableEq X] [DecidableEq Y]

variable [DecidableEq U] [DecidableEq V] [DecidableEq S] [DecidableEq T]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

theorem consistent_win (W : X → Y → U → V → Bool)
    (hw : ∀ x y u v, W x y u v = true ↔ D.left x y u = D.right x y v)
    (v : ι × κ → ℂ) (P1 P2 P4 : Projectors A ι) (Q1 Q2 Q4 : Projectors B κ) :
    Real.sqrt (event v P1 Q2 (fun a b =>
      !(W (D.first (D.row1 a).1) (D.last (D.col2 b).1) (D.row1 a).2 (D.col2 b).2))) ≤
      Real.sqrt (event v P4 Q4 D.c44) + Real.sqrt 2 *
        (Real.sqrt (event v P4 Q1 D.c41) + Real.sqrt (event v P1 Q1 D.c11) +
         Real.sqrt (event v P2 Q4 D.c24) + Real.sqrt (event v P2 Q2 D.c22)) := by
  rw [← D.loss12_eq W hw]
  exact consistent v P1 P2 P4 Q1 Q2 Q4 D.hybrid D.checks

end Closed

#print axioms Closed.consistent_win

end MIPStar.Connes.Dinur.BridgeHybrid

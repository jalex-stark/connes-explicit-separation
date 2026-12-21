import Connes.Dinur.BridgeClosed.Matching
import Deprecated.Connes.Dinur.BridgeHybrid.Closed
import Deprecated.Connes.Dinur.BridgeWalsh.Code
import Deprecated.Connes.Dinur.BridgeJoin.Charge

/-! Declarations formerly in `Connes.Dinur.BridgeClosed.Matching` that no main theorem uses. -/

/-!
The first character path and the closed comparison use the same strings.
Only the data in cell 12 are required to win the old game. No restriction
is imposed on the additional outcomes at the other endpoint.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeClosed
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.BridgeWalsh

variable {L M N A B X Y U V C ι κ : Type}

variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [Fintype M] [AddCommGroup M] [AddGroup N]
  {D : Closed A B X Y U V M M C} {G : Game X Y U V} {R : Grid L M N A B} {H : Twist M}

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

namespace Matches
variable (h : Matches D G R H) (S : Board L A B ι κ) {v : ℝ}
include h

variable [DecidableEq C]

theorem normalized_cross (hval : G.qValue ≤ v) (hv : v ≤ 1) (ξ : ι × κ → ℂ)
    (hξ : 0 < BridgeJoin.sq ξ) :
    Real.sqrt (1-v) ≤ Real.sqrt (event (normalizeVec ξ) S.row1 S.col2 D.hybrid.loss12) +
      Real.sqrt (S.cubeMean R H (normalizeVec ξ) unif) :=
  h.unit_cross S hval hv (normalizeVec ξ) (sq_normalize hξ)

end Matches

end MIPStar.Connes.Dinur.BridgeClosed

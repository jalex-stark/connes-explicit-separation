import Deprecated.Connes.Phase3Small.SprigTurnBase
import Deprecated.Connes.Phase3Small.TackRead

/-! Declarations formerly in `Connes.Phase3Small.SprigTurn` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Sprig
open Square Matrix Weft AltPort
open Tide (slim slim_proj)
open Win (sign)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ}
    (A P : Obs d) (Q R : Obs k) (i j : J) (m ℓ : Bool)
set_option maxHeartbeats 1200000

theorem rate_pos (ℓ z : Bool) : 0 ≤ rate ℓ z := by unfold rate; split <;> norm_num

end
end MIPStar.Connes.Phase3Small.Sprig

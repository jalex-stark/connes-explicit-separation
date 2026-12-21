import Connes.Phase3Small.Flow
import Deprecated.Connes.Phase3Small.Polar

/-! Declarations formerly in `Connes.Phase3Small.Flow` that no main theorem uses. -/

/-! Route both noninitial rows through the same seed. A direct shift
using the actual row respects the two signs of each accepted cell. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix AltPort
open Win (sign colsign gray)
open Wide (lo hi jump backjump ne locate band holds band_sum phase sign_rule)
open Nine (round_left round_right times factor modulus)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Snap T ε)

namespace Flow
open Shift (start middle)

theorem available : Nonempty (Moves g) := by
  have w (x : J) (a : I) : ∃ u : U d, (x=0 → u = g.F (gray a)) ∧
      (x ≠ 0 → Square.Close (15*ε) (u.val * start g) ((2:ℂ) • (target g x a * start g))) := by
    by_cases h : x=0
    · exact ⟨_,fun _ => rfl,fun q => False.elim (q h)⟩
    obtain ⟨u,t⟩ := to_alice g x h a
    exact ⟨u,fun q => False.elim (h q),fun _ => t⟩
  choose u hu using w
  choose v hv using to_bob g
  exact ⟨⟨u,v,fun a => (hu 0 a).1 rfl,fun x h a => (hu x a).2 h,hv⟩⟩

namespace Moves
variable {g} (t : Moves g)

end Moves
end Flow

end
end MIPStar.Connes.Phase3Small

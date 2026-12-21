import Deprecated.Connes.Phase3Gap.AshGameBase
import Deprecated.Connes.Phase3Gap.Radius
import Deprecated.Connes.Phase3Obstruction.QuadResult
import Deprecated.Connes.Phase3Gap.Slim

/-! Declarations formerly in `Connes.Phase3Gap.AshGame` that no main theorem uses. -/

/-! Redistribute the Single11 payload by the color and outcome of
each slot, using at most 1 live slots for Alice and 1 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Ash
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem at_threshold {i z : ℕ} (f : Weft.Forces Weft.Equal.board z) (h : ¬ Witness (tiny i)) :
    Bundle.Result small 42 41 7 7 (2*i+2*z+69) := by
  obtain ⟨G, _, ⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  rw [show 2*i+2*z+69 = loss i z 11 by unfold loss price; omega]
  exact Slim.close v.base.nontrivial v.base.central hg (by decide) layout first last f h

theorem closed : Bundle.Result small 42 41 7 7 433 :=
  at_threshold (i:=167) (z:=15) (Radius.braidRows Weft.Equal.valid) Phase3Obstruction.no167

end MIPStar.Connes.Phase3Gap.Ash

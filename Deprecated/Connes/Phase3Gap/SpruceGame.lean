import Connes.Phase3Gap.SpruceGame
import Deprecated.Connes.Phase3Gap.Radius
import Deprecated.Connes.Phase3Obstruction.QuadResult

/-! Declarations formerly in `Connes.Phase3Gap.SpruceGame` that no main theorem uses. -/

/-! Redistribute the Single14x8 payload by the color and outcome of
each slot, using at most 3 live slots for Alice and 3 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Spruce
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem at_threshold {i z : ℕ} (f : Weft.Forces Single14x8.baseBoard z) (h : ¬ Witness (tiny i)) :
    Bundle.Result small 18 11 13 13 (2*i+2*z+66) := by
  obtain ⟨G, _, ⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Single14x8.valid0 v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  rw [show 2*i+2*z+66 = loss i z 8 by unfold loss price; omega]
  exact Slim.close v.base.nontrivial v.base.central hg (by decide) layout first last f h

theorem closed : Bundle.Result small 18 11 13 13 424 :=
  at_threshold (i:=167) (z:=12) (Radius.braidBase) Phase3Obstruction.no167

#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.Spruce

import Deprecated.Connes.Phase3Gap.ElmGameBase
import Deprecated.Connes.Phase3Gap.Radius
import Deprecated.Connes.Phase3Obstruction.QuadResult
import Deprecated.Connes.Phase3Gap.Slim

/-! Declarations formerly in `Connes.Phase3Gap.ElmGame` that no main theorem uses. -/

/-! Redistribute the Single10 payload by the color and outcome of
each slot, using at most 2 live slots for Alice and 2 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Elm
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem at_threshold {i z : ℕ} (f : Weft.Forces Saber39x40.board z) (h : ¬ Witness (tiny i)) :
    Bundle.Result small 20 20 10 10 (2*i+2*z+67) := by
  obtain ⟨G, _, ⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+67 = loss i z 9 by unfold loss price; omega]
  exact Slim.close v.base.nontrivial v.base.central hg (by decide) layout first last f h

theorem closed : Bundle.Result small 20 20 10 10 471 :=
  at_threshold (i:=167) (z:=35) (Radius.saberRows Saber39x40.valid) Phase3Obstruction.no167

end MIPStar.Connes.Phase3Gap.Elm

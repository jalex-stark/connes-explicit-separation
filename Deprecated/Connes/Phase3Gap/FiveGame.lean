import Connes.Phase3Gap.FiveGame
import Deprecated.Connes.Phase3Gap.FiveSound
import Deprecated.Connes.Phase3Gap.TightForces
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Gap.FiveGame` that no main theorem uses. -/

/-! Five questions on either side. Inner coloring and assignment found
by finite search, then checked here by reduction in the kernel. -/
namespace MIPStar.Connes.Phase3Gap.Five
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768

theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) : Result small (2*r+193) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*r+193 = bits r 56 by unfold bits budget; omega]
  exact close v.base.nontrivial v.base.central hg layout rfl rfl routed
    (Tight.saber Saber39x40.valid) h

theorem closed : Result small 577 := at_threshold (r:=192) Carry.no

#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.Five

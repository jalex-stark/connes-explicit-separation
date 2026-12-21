import Connes.Phase3Gap.WovenGame
import Deprecated.Connes.Phase3Gap.BundleSound
import Deprecated.Connes.Phase3Gap.TightForces
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Gap.WovenGame` that no main theorem uses. -/

/-! A 4 × 4 game using two layers with 3 active outer outcomes
and at most 10 payload slots at each question. The placement and the
finite checks are self-contained. -/
namespace MIPStar.Connes.Phase3Gap.Woven
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Bundle
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem at_threshold {i z : ℕ} (f : Weft.Forces ShiftedBoard.board z) (h : ¬ Witness (tiny i)) :
    Result small 4 4 43 43 (2*i+2*z+80) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer ShiftedBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+80 = bits i z 0 4 by unfold Bundle.bits Bundle.budget; omega]
  exact Bundle.close v.base.nontrivial v.base.central hg (by decide) valid f h

theorem closed : Result small 4 4 43 43 576 :=
  at_threshold (i:=192) (z:=56) (Tight.saber ShiftedBoard.valid) Carry.no

#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.Woven

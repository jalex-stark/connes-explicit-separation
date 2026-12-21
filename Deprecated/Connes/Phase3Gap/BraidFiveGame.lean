import Connes.Phase3Gap.BraidFiveGame
import Deprecated.Connes.Phase3Gap.BundleSound
import Deprecated.Connes.Phase3Gap.TightForces
import Deprecated.Connes.CarryGames

/-! Declarations formerly in `Connes.Phase3Gap.BraidFiveGame` that no main theorem uses. -/

/-! A 5 × 5 game using two layers with 3 active outer outcomes
and at most 9 payload slots at each question. The placement and the
finite checks are self-contained. -/
namespace MIPStar.Connes.Phase3Gap.BraidFive
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Bundle
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem at_threshold {i z : ℕ} (f : Weft.Forces Weft.Equal.board z) (h : ¬ Witness (tiny i)) :
    Result small 5 5 40 40 (2*i+2*z+81) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  rw [show 2*i+2*z+81 = bits i z 0 5 by unfold Bundle.bits Bundle.budget; omega]
  exact Bundle.close v.base.nontrivial v.base.central hg (by decide) valid f h

theorem closed : Result small 5 5 40 40 527 :=
  at_threshold (i:=192) (z:=31) (Tight.braid Weft.Equal.valid) Carry.no

#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.BraidFive

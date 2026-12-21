import Connes.Phase3Gap.CedarGame
import Deprecated.Connes.Phase3Gap.Radius
import Deprecated.Connes.Phase3Obstruction.QuadResult

/-! Declarations formerly in `Connes.Phase3Gap.CedarGame` that no main theorem uses. -/

/-! Redistribute the Single17x12 payload by the color and outcome of
each slot, using at most 2 live slots for Alice and 2 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Cedar
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem at_threshold {i z : ℕ} (f : Weft.Forces Single17x12.baseBoard z) (h : ¬ Witness (tiny i)) :
    Bundle.Result small 34 23 10 10 (2*i+2*z+68) := by
  obtain ⟨G, _, ⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  rw [show 2*i+2*z+68 = loss i z 10 by unfold loss price; omega]
  exact Slim.close v.nontrivial v.central hg (by decide) layout first last f h

theorem closed : Bundle.Result small 34 23 10 10 402 :=
  at_threshold (i:=167) (z:=0) (Six.foldBase) Phase3Obstruction.no167

#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.Cedar

import Connes.Phase3Gap.JetGame
import Deprecated.Connes.Phase3Gap.Skiff
import Deprecated.Connes.Phase3Wing.TwillBundle
import Deprecated.Connes.Phase3Gap.WovenGame

/-! Declarations formerly in `Connes.Phase3Gap.JetGame` that no main theorem uses. -/

/-! A four-question table compressing both sides. One moved row
uses a different first mirror. Its former mirror can now be queried
conditionally. On two old columns the selector is conditional too. -/
namespace MIPStar.Connes.Phase3Gap.Jet
open Square Crown Tradeoff Bundle Bay
open Tradeoff.Single (Plan)
set_option maxHeartbeats 34000000
set_option maxRecDepth 65536

theorem accepted : Blend.safe JetBoard.plan Saber.table rules JetBoard.partner := by decide +kernel

theorem base {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 37*C ≤ 16*2^z) :
    Point.Forces original z :=
  Fork.forces JetBoard.valid JetBoard.ready accepted ok h e

theorem point_at {i z : ℕ} (f : Point.Forces original z) (h : ¬ Point.Witness (tiny i)) :
    Result small 4 4 40 40 (2*i+2*z+64) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer JetBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+64 = Phase3Wing.Twill.Bundle.point_bits i (z+7) 0 4 by
    unfold Phase3Wing.Twill.Bundle.point_bits Phase3Wing.Twill.Bundle.point_budget; omega]
  exact Phase3Wing.Twill.Bundle.weak_close equiv safeA safeB v.base.nontrivial v.base.central
    (Skiff.good _ (Bay.good _ _ (Branch.good _ _ hg))) (by decide) routing (Skiff.forces verified f) h

#print axioms accepted
#print axioms base
#print axioms point_at
end MIPStar.Connes.Phase3Gap.Jet

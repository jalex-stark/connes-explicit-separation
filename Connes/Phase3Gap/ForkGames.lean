import Connes.Phase3Gap.ForkRecover
import Connes.Phase3Gap.BlendPlans
import Connes.Phase3Gap.ReachSlim
import Connes.Phase3Wing.TwillBundle

/-! Both smaller alphabets are certified at the cost of the more
expensive reconstruction, with no extra factor from the second one. -/

namespace MIPStar.Connes.Phase3Gap.Bay
open Square Crown Tradeoff Bundle
set_option maxHeartbeats 4200000
set_option maxRecDepth 32768

theorem fork_price {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 37*C ≤ 16*2^z) :
    Point.Forces board z :=
  Fork.forces LoomBoard.valid LoomBoard.ready Blend.bay ok h e

theorem reach_at {i z : ℕ} (f : Point.Forces board z) (h : ¬ Point.Witness (tiny i)) :
    Result small 4 4 41 41 (2*i+2*z+50) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer LoomBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+50 = Phase3Wing.Twill.Bundle.point_bits i z 0 4 by unfold Phase3Wing.Twill.Bundle.point_bits Phase3Wing.Twill.Bundle.point_budget; omega]
  exact Phase3Wing.Twill.Bundle.weak_close equiv safeA safeB v.base.nontrivial v.base.central
    (good _ _ (Branch.good _ _ hg)) (by decide) routing f h

#print axioms fork_price
#print axioms reach_at
end MIPStar.Connes.Phase3Gap.Bay

namespace MIPStar.Connes.Phase3Gap.Twill
open Square Crown Tradeoff Slim
set_option maxHeartbeats 4200000
set_option maxRecDepth 32768

theorem fork_price {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 37*C ≤ 16*2^z) :
    Point.Forces board z :=
  Fork.forces TwillBoard.valid TwillBoard.ready Blend.twill ok h e

theorem reach_at {i z : ℕ} (f : Point.Forces board z) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 10 10 15 15 (2*i+2*z+35) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer TwillBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+35 = Phase3Wing.Twill.Slim.point_loss i z 7 by unfold Phase3Wing.Twill.Slim.point_loss Phase3Wing.Twill.Slim.point_price; omega]
  exact Slim.reach_close equiv v.base.nontrivial v.base.central
    (Bay.good _ _ (Branch.good _ _ hg)) (by decide) layout safeA safeB f h

#print axioms fork_price
#print axioms reach_at
end MIPStar.Connes.Phase3Gap.Twill

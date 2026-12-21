import Deprecated.Connes.Phase3Wing.TwillBundleBase
import Deprecated.Connes.Phase3Gap.LoomGameBase

namespace MIPStar.Connes.Phase3Gap.Loom
open Square Crown Tradeoff Bundle
theorem reach_at {i z : ℕ} (f : Point.Forces LoomBoard.board z) (h : ¬ Point.Witness (tiny i)) :
    Result small 4 4 43 41 (2*i+2*z+50) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer LoomBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+50 = Phase3Wing.Twill.Bundle.point_bits i z 0 4 by unfold Phase3Wing.Twill.Bundle.point_bits Phase3Wing.Twill.Bundle.point_budget; omega]
  exact Phase3Wing.Twill.Bundle.weak_close compatible safeA safeB v.base.nontrivial v.base.central
    (Branch.good _ _ hg) (by decide) valid f h

end MIPStar.Connes.Phase3Gap.Loom

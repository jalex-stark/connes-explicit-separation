import Connes.Phase3Gap.LoomGame
import Deprecated.Connes.Phase3Gap.WovenGame
import Deprecated.Connes.Phase3Gap.BranchLayer
import Deprecated.Connes.Phase3Gap.BranchRecover

/-! Declarations formerly in `Connes.Phase3Gap.LoomGame` that no main theorem uses. -/

/-! A uniform game on four questions each. Send the second bit of a
moved row only on one outcome of the first. -/
namespace MIPStar.Connes.Phase3Gap.Loom
open Square Crown Tradeoff Bundle Woven
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem force {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 11*C ≤ 4*2^z) :
    Point.Forces LoomBoard.board z :=
  Branch.forces LoomBoard.valid LoomBoard.ready h e

theorem point_at {i z : ℕ} (f : Point.Forces LoomBoard.board z) (h : ¬ Point.Witness (tiny i)) :
    Result small 4 4 43 41 (2*i+2*z+54) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer LoomBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+54 = point_bits i z 0 4 by unfold Bundle.point_bits Bundle.point_budget; omega]
  exact Bundle.weak_close compatible safeA safeB v.base.nontrivial v.base.central
    (Branch.good _ _ hg) (by decide) valid f h

#print axioms force
#print axioms point_at
end MIPStar.Connes.Phase3Gap.Loom

import Deprecated.Connes.Phase3Gap.BayGameBase
import Deprecated.Connes.Phase3Gap.BayRecover
import Deprecated.Connes.Phase3Gap.LoomGame

/-! Declarations formerly in `Connes.Phase3Gap.BayGame` that no main theorem uses. -/

/-! Use three labels on the moved columns and on selected retained rows.
The representative for each conditional sign is checked by the kernel. -/
namespace MIPStar.Connes.Phase3Gap.Bay
open Square Crown Tradeoff Bundle
open Tradeoff.Single (Plan)
set_option maxHeartbeats 28000000
set_option maxRecDepth 65536

theorem point_at {i z : ℕ} (f : Point.Forces LoomBoard.board z) (h : ¬ Point.Witness (tiny i)) :
    Result small 4 4 41 41 (2*i+2*z+68) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer LoomBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+68 = point_bits i (z+7) 0 4 by unfold Bundle.point_bits Bundle.point_budget; omega]
  exact Bundle.weak_close equiv safeA safeB v.base.nontrivial v.base.central
    (good _ _ (Branch.good _ _ hg)) (by decide) routing (forces ok f) h

end MIPStar.Connes.Phase3Gap.Bay

import Connes.Phase3Gap.RillBraid
import Deprecated.Connes.Phase3Gap.LaneBraid

/-! Declarations formerly in `Connes.Phase3Gap.RillBraid` that no main theorem uses. -/

/-! Charge the two directions of a cycle separately when this
shortens the proof. The input table and letters are unchanged. -/
namespace MIPStar.Connes.Phase3Gap.RillBraid
open Square Win Braid.Frame LaneBraid
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
variable {G : Type} [Group G]
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

theorem seed7 : Crest.Bound s.Z ε 0 (letters s 7)⁻¹ (s.ray 12 2 1 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 12 1 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

theorem seed15 : Crest.Bound s.Z ε 0 (letters s 15)⁻¹ (s.ray 18 2 3 false) := by
  change Crest.Bound s.Z ε 0 (s.ray 18 3 2 false)⁻¹ _
  rw [Attempt.ray_inv]
  exact Crest.Bound.same _ _ _

end
end MIPStar.Connes.Phase3Gap.RillBraid

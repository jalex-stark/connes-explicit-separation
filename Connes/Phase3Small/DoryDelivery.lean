import Connes.Phase3Small.DoryMore
import Connes.Phase3Small.CrewOffer

namespace MIPStar.Connes.Phase3Small.Dory
open Square Weft Crew Oar
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

theorem deliver {ε : ℝ} (h0 : Batch first ε) :
    ∃ (d k : ℕ) (T : Rect d k), size T = 1 ∧
      Nonempty (Attempt table T (26128*ε)) := by
  have h1 := Moor.advance (by decide) (by decide) (by decide) DoryMore.stage h0
  rw [show 8*(↑(3266:ℕ)*ε) = 26128*ε by push_cast; ring] at h1
  exact finish h1

#print axioms deliver
end
end MIPStar.Connes.Phase3Small.Dory

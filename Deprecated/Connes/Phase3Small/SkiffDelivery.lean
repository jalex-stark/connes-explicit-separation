import Deprecated.Connes.Phase3Small.DeckA
import Deprecated.Connes.Phase3Small.DeckB
import Deprecated.Connes.Phase3Small.DeckC
import Deprecated.Connes.Phase3Small.DeckD
import Deprecated.Connes.Phase3Small.DeckE
import Deprecated.Connes.Phase3Small.CrewOffer

namespace MIPStar.Connes.Phase3Small.Skiff
open Square Weft Crew Deck
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

theorem deliver {ε : ℝ} (h0 : Batch first ε) :
    ∃ (d k : ℕ) (T : Rect d k), size T = 1 ∧
      Nonempty (Attempt table T (103496580886364160*ε)) := by
  have h1 := advance (by decide) (by decide) (by decide) DeckA.stage h0
  have h2 := advance (by decide) (by decide) (by decide) DeckB.stage h1
  have h3 := advance (by decide) (by decide) (by decide) DeckC.stage h2
  have h4 := advance (by decide) (by decide) (by decide) DeckD.stage h3
  have h5 := advance (by decide) (by decide) (by decide) DeckE.stage h4
  rw [show 8*(↑(579:ℕ)*(8*(↑(298:ℕ)*(8*(↑(121:ℕ)*(8*(↑(383:ℕ)*(8*(↑(395:ℕ)*(ε)))))))))) = 103496580886364160*ε by push_cast; ring] at h5
  exact finish h5

end
end MIPStar.Connes.Phase3Small.Skiff

import Connes.Phase3Gap.Estuary
import Deprecated.Connes.Phase3Gap.LaneSaber
import Deprecated.Connes.Phase3Gap.Chord
import Deprecated.Connes.Phase3Gap.Sectors

/-! Declarations formerly in `Connes.Phase3Gap.Estuary` that no main theorem uses. -/

/-! Compute the mirror error of each generator under the two
lifts. Only slot three moves between the three sheets. -/
namespace MIPStar.Connes.Phase3Gap.Estuary
open Square Crest Panels BlockBias.Saber
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem allMirrors {X : Fin 24 → U d} {Y : Fin 24 → U k}
    (m : ∀ i, Moves Z η (three i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 27) :
    Moves Z η 28000000 (expand X i) (expand Y i) := by
  fin_cases i
  · exact (m 0).weaken (by decide) p
  · exact (m 1).weaken (by decide) p
  · exact (m 2).weaken (by decide) p
  · exact (m 3).weaken (by decide) p
  · exact (m 4).weaken (by decide) p
  · exact (m 5).weaken (by decide) p
  · exact (m 6).weaken (by decide) p
  · exact (((m 1).inv.mul (m 5)).mul (m 1)).weaken (by decide) p
  · exact (m 7).weaken (by decide) p
  · exact (((m 1).inv.mul (m 2)).mul (m 1)).weaken (by decide) p
  · exact (m 8).weaken (by decide) p
  · exact (m 9).weaken (by decide) p
  · exact (m 10).weaken (by decide) p
  · exact (m 11).weaken (by decide) p
  · exact (m 12).weaken (by decide) p
  · exact (m 13).weaken (by decide) p
  · exact (m 14).weaken (by decide) p
  · exact (m 15).weaken (by decide) p
  · exact (m 16).weaken (by decide) p
  · exact (m 18).weaken (by decide) p
  · exact ((m 18).mul (m 18)).weaken (by decide) p
  · exact ((m 4).mul (m 0)).weaken (by decide) p
  · exact ((m 7).mul (m 2)).weaken (by decide) p
  · exact ((((m 1).inv.mul (m 2)).mul (m 1)).mul (m 7)).weaken (by decide) p
  · exact ((m 8).mul (m 9)).weaken (by decide) p
  · exact (m 22).weaken (by decide) p
  · exact (m 23).weaken (by decide) p

end
end MIPStar.Connes.Phase3Gap.Estuary

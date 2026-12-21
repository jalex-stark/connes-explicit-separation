import Connes.SixBalanced
import Deprecated.Connes.SixGate
import Deprecated.Connes.Accel.Six
import Deprecated.Connes.Ease.Main
import Deprecated.Connes.FineCut.Reconstruct
import Deprecated.Connes.Accel.Sharp

/-! Declarations formerly in `Connes.SixBalanced` that no main theorem uses. -/

/-! RELATIVE §7. Two rounds of spectral trimming, with the balanced
source for extracting the six-entry approximation. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section

theorem Gives.rigid {r : ℕ} (f : Gives r) (up : r ≤ 3800) : Rigidity (tiny (r+86)) := by
  intro d _ B g
  obtain ⟨u,v⟩ := Accel.base_tight g up le_rfl
  obtain ⟨A,a⟩ := f B.H u
  obtain ⟨D,b⟩ := f B.G v
  exact Ease.four g (tiny_anti (by omega)) a b

theorem rigid_balanced : Rigidity (tiny 458) := gives372.rigid (by decide)

end
end MIPStar.Connes.Crown

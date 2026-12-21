import Connes.Phase3Small.Schedule
import Deprecated.Connes.Phase3Small.Rich
import Deprecated.Connes.Phase3Small.Original

/-! Declarations formerly in `Connes.Phase3Small.Schedule` that no main theorem uses. -/

/-! Link schedules for the second square. The fit certificate consists
only of inequalities between small natural numbers. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix Finset
open Double (Test)
open Win (sign colsign)
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

theorem always (r : p.Centers) : Fits r .general := by
  have top (i j : J) : charge r i j ≤ 6 := by unfold charge; split <;> decide
  intro j
  simp only [Tier.shift,Tier.select,Tier.change,Fin.sum_univ_three]
  refine ⟨?_,top 0 j,?_⟩ <;>
    linarith only [top 0 j,top 1 j,top 2 j,top 0 0,top 0 1,top 0 2,top 1 0,top 1 1,
      top 1 2,top 2 0,top 2 1,top 2 2]

noncomputable section

namespace Aligned
variable (s : Aligned p c T δ) (r : p.Centers) {τ : Tier}

end Aligned
end
end MIPStar.Connes.Phase3Small

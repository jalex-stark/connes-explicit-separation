import Connes.BlockWing.Stage
import Deprecated.Connes.Prism.Advance

/-! Declarations formerly in `Connes.BlockWing.Stage` that no main theorem uses. -/

/-! Extend the earlier staged decoder by retaining conflicts between two
conditional readings even before the reported sign has a mirror. -/
namespace MIPStar.Connes.BlockWing

open Matrix AltPort Square Trit Clip Cross Prism
noncomputable section
variable {d k l w n t : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w} {g : Registers T Q δ}

theorem simple {n t : ℕ} (h : Releases s f n t) : StepTest s f n t := by
  intro d k T Q δ X g e _
  exact h g e

end
end MIPStar.Connes.BlockWing

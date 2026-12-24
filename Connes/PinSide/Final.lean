import Connes.PinSide.Board
import LeanMipstar.Game.Basic
import Connes.Amplify.Table
import Connes.Amplify.Labels
import Connes.PinSide.Honest
import Connes.PinSide.FiniteItem
import LeanMipstar.Game.Projective

import Connes.PinScore.Bounds

/-! The 61-sign compiler in general dimension. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)

noncomputable def base := 1 - 2 * ((draws s).length : ℝ) / (sizeWeight s : ℝ)
noncomputable def gap (δ : ℝ) :=
  9/25 * (((spec s).pairs.length : ℝ) * δ) / (sizeWeight s : ℝ)

variable (hs : Ready s) (he : Free s e)
include hs

theorem denominator : 0 < (sizeWeight s : ℝ) := by
  have ht : (s 0).tests ≠ [] := hs.present 0
  obtain ⟨t,h⟩ := List.exists_mem_of_ne_nil _ ht
  have hd := List.length_pos_of_mem ((mem_draws s (0,t)).mpr h)
  exact_mod_cast show 0 < sizeWeight s by rw [sizeWeight]; omega

end MIPStar.Connes.PinSide

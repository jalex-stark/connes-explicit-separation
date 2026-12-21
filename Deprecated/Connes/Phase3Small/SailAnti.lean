import Deprecated.Connes.Phase3Small.SailAntiBase
import Deprecated.Connes.Phase3Small.TwigOffer
import Deprecated.Connes.Phase3Gap.LaneStart

/-! Declarations formerly in `Connes.Phase3Small.SailAnti` that no main theorem uses. -/

/-! The first control acts with opposite signs at the ends
of every vertical and diagonal edge. -/
namespace MIPStar.Connes.Phase3Small.Sail
open Square Matrix Weft
open Twig (page)
open Birch (trimmed)
open Win (gray sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε h : ℝ}
    {s : Attempt page T ε} {x : Fin 51} {y : Fin 31} {i j : I}

theorem alert8 (s : Attempt page T ε) :
    Twig.Anti (Twig.control s) ((s.P 33).row 0) T (276*ε) := by
  have h := Twig.both (c8_01 s) (c8_23 s) e33_01 e33_23 rfl
  norm_num at h
  exact h

end
end MIPStar.Connes.Phase3Small.Sail

import Deprecated.Connes.Phase3Small.BirchBase
import Connes.FocusLinks
import Deprecated.Connes.Phase3Small.TiltHalf
import Connes.Weft.Part

/-! The first control acts with opposite signs at the ends
of every vertical and diagonal edge. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Matrix Weft
open Win (gray sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε h : ℝ}
    {s : Attempt page T ε} {x : Fin 51} {y : Fin 31} {i j : I}

def Anti (C A : U d) (X : Rect d k) (a : ℝ) : Prop :=
  Square.Close a (A.val * (C.val * X)) (-(C.val * (A.val * X)))

end
end MIPStar.Connes.Phase3Small.Birch

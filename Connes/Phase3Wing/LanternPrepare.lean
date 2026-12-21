import Connes.Phase3Wing.LanternGuard

/-! Combine the two orthogonal errors of the selector before the triangle inequality. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small
open Win (sign)
open Wide (lo hi ne backjump)
open Nine (factor times)
open Phase3Small.Flow (base cut factor_small)
open Phase3Small.Shift (start cell middle)
open Phase3Small.Turn (create erase create_val erase_val formula)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    {r : Gauge g A B C} (ok : Fine r)

def prep (r : Gauge g A B C) (j : J) (b : I) :=
  lane r j + tip r (sep (lo j b) (hi j b)) + (283/200)*tip r j

include ok

end
end MIPStar.Connes.Phase3Wing.Lantern

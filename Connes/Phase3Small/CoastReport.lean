import Connes.Phase3Small.Coast

namespace MIPStar.Connes.Phase3Small.Coast
open Square Matrix
open Duo (Site)
open Double (Test Slot)
open Mask (same_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Grain.Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : w.Paths r) (f : Grain.Fits r)

def lprice (u : Slot) :=
  if r.x (w.p.w.row u.1) = u.1 then 0 else
  if Mask.Same (w.left u.1) (w.p.left u.1) u.2 then left w.p u.1 else 1144

def rprice (v : Slot) :=
  if r.y (w.p.w.col v.1) = v.1 then 0 else
  if Mask.Same (w.right v.1) (w.p.right v.1) v.2 then right w.p v.1 else 1144

def radius (u v : Slot) := lprice (w:=w) r u + rprice (w:=w) r v + central (w.p.w.row u.1) (w.p.w.col v.1) + 88

include q hd t z f

end
end MIPStar.Connes.Phase3Small.Coast

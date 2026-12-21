import Connes.Phase3Small.BeamCosting

namespace MIPStar.Connes.Phase3Small.Beam.Read
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign direct change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Checked (w:=w) r s u c)
    (valid : u.Valid c)

def alice (x : Fin l) : Obs d := plain (D.a (s.p.x x))
def bob (y : Fin (m+t)) : Obs k := plain (D.b (s.p.y y))

include D h

end
end MIPStar.Connes.Phase3Small.Beam.Read

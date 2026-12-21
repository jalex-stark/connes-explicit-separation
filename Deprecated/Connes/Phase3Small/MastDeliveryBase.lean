import Deprecated.Connes.Phase3Small.MastGate

namespace MIPStar.Connes.Phase3Small.Mast
open Square Matrix Weft
open Win (sign)
open Tide (slim slim_proj)
open Harbor (Rates alice bob)
open Mux (Meter)
open Phase3Weft (comm)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ α β : ℝ} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
   (a : Aim l m t)

def pin : Meter Bool d :=
  Dock.project (Dock.block (slim (Tide.plain (D.a a.ctrl)) a.aux)
    (slim (alice D a.pos) a.aux) (slim (alice D a.neg) a.aux) a.on)

def Near (b : Bool) (Q : Obs k) (n : ℝ) :=
  Square.Close (n*δ) ((pin D a).P true*(T*part Q 0 b)) (T*(part Q 0 b*part Q 1 true))

theorem joined (p : Meter Bool d) (b : Bool) {B C : M k}
    (e : Square.Close α (p.P b*T) (T*B))
    (f : Square.Close β (p.P (!b)*T) (T*C)) :
    Square.Close (α+β) (T*B+T*C) T := by
  have h := e.symm.add f.symm
  rw [← Matrix.add_mul,Phase3Gap.complement p b,add_sub_cancel,Matrix.one_mul] at h
  exact h

theorem swap (p u v : Meter Bool d) (b : Bool) :
    Dock.block p v u (!b) = Dock.block p u v b := by
  cases b
  · exact Dock.exchange _ _ _
  · exact (Dock.exchange _ _ _).symm

set_option maxHeartbeats 2000000

end
end MIPStar.Connes.Phase3Small.Mast

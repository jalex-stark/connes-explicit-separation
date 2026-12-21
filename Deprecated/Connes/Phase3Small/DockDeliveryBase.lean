import Deprecated.Connes.Phase3Small.DockGate

namespace MIPStar.Connes.Phase3Small.Dock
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
  project (block (slim (alice D a.control) 0) (slim (alice D a.pos) 0)
    (slim (alice D a.neg) 0) true)

def seen (x : Fin l) : Obs d :=
  if x = a.spare then asObs (pin D a) else alice D x

def Near (b : Bool) (Q : Obs k) (n : ℝ) :=
  Square.Close (n*δ) ((pin D a).P true*(T*part Q 0 b)) (T*(part Q 0 b*part Q 1 true))

theorem joined (p : Meter Bool d) {B C : M k}
    (e : Square.Close α (p.P true*T) (T*B))
    (f : Square.Close β (p.P false*T) (T*C)) :
    Square.Close (α+β) (T*B+T*C) T := by
  have h := e.symm.add f.symm
  have g := p.ok.total
  rw [Fintype.sum_bool] at g
  rw [← Matrix.add_mul,g,Matrix.one_mul] at h
  exact h

end
end MIPStar.Connes.Phase3Small.Dock

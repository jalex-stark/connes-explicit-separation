import Connes.Phase3Small.CoastRates
import Connes.Phase3Small.Relay

namespace MIPStar.Connes.Phase3Small.Coast
open Square Matrix
open Double (Slot)
open Mux (Meter)
noncomputable section
variable {n m : ℕ} {w : Mask} (r : w.p.Centers) (s : Relay n m) (c : Weft.Play n m)

def extra (x : Fin n) (y : Fin m) :=
  if s.p.pass x y = s.p.x x then 0 else
  matchCost (w:=w) r (s.p.x x) (s.via x y) + matchCost (w:=w) r (s.p.pass x y) (s.via x y)

def cost (x : Fin n) (y : Fin m) :=
  extra (w:=w) r s x y + hitCost (w:=w) r (s.p.pass x y) (s.p.y y)

def Paid (budget : ℕ) :=
  ∀ x, ∀ y ∈ c.choices x, cost (w:=w) r s x y ≤ budget

variable {s c r} {d k budget : ℕ} {T : Rect d k} {δ : ℝ}
   (D : Rates (w:=w) r (s.board c) T δ) (h : s.Valid w c) (bill : Paid (w:=w) r s c budget)
include D h

include bill

end
end MIPStar.Connes.Phase3Small.Coast

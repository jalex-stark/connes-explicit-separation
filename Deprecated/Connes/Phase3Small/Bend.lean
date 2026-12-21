import Connes.Phase3Small.Bend
import Deprecated.Connes.Phase3Small.Sharp
import Deprecated.Connes.BlockBias.Read
import Deprecated.Connes.Sail.Pulse

/-! Declarations formerly in `Connes.Phase3Small.Bend` that no main theorem uses. -/

/-! Placement and encoding data generated from Bend.json by emit.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Bend
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def xs : List ℕ :=
  [0,7,5]

def ys : List ℕ :=
  [2,5,0]

def cell : List (ℕ × ℕ) :=
  [(2,4),(0,9),(1,1),(11,10),(11,5),(8,7),(5,2),(9,11),(5,7)]

def rowPaths : List (ℕ × ℕ) :=
  [(2,4),(0,9),(2,10),(2,11),(2,10),(2,11),(0,9),(0,9),
    (9,6),(9,6),(5,2),(9,11),(11,9),(8,3),(11,10),(11,5),
    (11,10),(11,9),(9,11),(9,3),(9,11),(9,11),(11,10),(11,9)]

def colPaths : List (ℕ × ℕ) :=
  [(1,1),(8,7),(1,1),(7,7),(2,4),(11,10),(8,7),(9,0),
    (0,8),(8,10),(0,9),(11,5),(9,11),(9,11),(1,1),(8,7),
    (0,8),(7,10),(3,9),(11,5),(2,4),(11,10),(2,5),(10,11)]

def x (i : J) := site (xs.getD i.val 0)
def y (j : J) := site (ys.getD j.val 0)

def route (u v : Site) (z : ℕ × ℕ) :=
  decide (frame.bridge u v (site z.1) (site z.2))

theorem path_of {u v : Site} {z : ℕ × ℕ} (h : route u v z = true) : frame.path u v :=
  ⟨site z.1,site z.2,of_decide_eq_true h⟩

theorem center : ∀ i j : J, route (x i) (y j) (cell.getD (3*i.val+j.val) (0,0)) =
    true := by decide +kernel

theorem across : ∀ (i : J) (a : I),
    route (i,a) (y (frame.a (i,a)).1) (rowPaths.getD (2*number (i,a)) (0,0)) = true ∧
    route (i,a) (y (frame.a (i,a)).2) (rowPaths.getD (2*number (i,a)+1) (0,0)) = true :=
  by decide +kernel

theorem back : ∀ (j : J) (b : I),
    route (x (frame.b (j,b)).1) (j,b) (colPaths.getD (2*number (j,b)) (0,0)) = true ∧
    route (x (frame.b (j,b)).2) (j,b) (colPaths.getD (2*number (j,b)+1) (0,0)) = true :=
  by decide +kernel

def centers : frame.Centers where
  x := x
  y := y
  rx := by decide
  cy := by decide
  cells i j := path_of (center i j)
  first u := ⟨path_of (across u.1 u.2).1,path_of (across u.1 u.2).2⟩
  last v := ⟨path_of (back v.1 v.2).1,path_of (back v.1 v.2).2⟩

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 52 55 (2*r+196) := by
  rw [show 2*r+196 = Sharp.bits r 59 by unfold Sharp.bits Sharp.budget; omega]
  exact Sharp.code centers layout BendPayload.forces h wins

end MIPStar.Connes.Phase3Small.Bend

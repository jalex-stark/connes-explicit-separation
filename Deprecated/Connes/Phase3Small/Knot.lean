import Connes.Phase3Small.Knot
import Deprecated.Connes.Phase3Small.Sharp

/-! Declarations formerly in `Connes.Phase3Small.Knot` that no main theorem uses. -/

/-! Placement and encoding data generated from Knot.json by emit.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Knot
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def xs : List ℕ :=
  [7,1,4]

def ys : List ℕ :=
  [0,7,3]

def cell : List (ℕ × ℕ) :=
  [(9,5),(7,10),(9,3),(1,11),(1,10),(3,6),(5,2),(8,10),(6,6)]

def rowPaths : List (ℕ × ℕ) :=
  [(3,9),(3,9),(1,11),(1,10),(1,11),(1,10),(3,8),(3,9),
    (5,2),(8,10),(5,11),(8,7),(5,11),(8,4),(9,5),(7,10),
    (8,0),(8,10),(9,11),(10,8),(9,11),(10,8),(9,5),(7,10)]

def colPaths : List (ℕ × ℕ) :=
  [(9,5),(1,11),(1,6),(1,6),(11,5),(2,11),(9,3),(3,6),
    (10,8),(2,10),(11,5),(2,11),(9,3),(3,6),(7,10),(1,10),
    (7,10),(3,7),(3,6),(6,6),(11,10),(2,10),(9,5),(2,11)]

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
    Duo.Result small 56 56 (2*r+146) := by
  rw [show 2*r+146 = Sharp.bits r 34 by unfold Sharp.bits Sharp.budget; omega]
  exact Sharp.code centers layout KnotPayload.forces h wins

#print axioms centers
#print axioms at_threshold
end MIPStar.Connes.Phase3Small.Knot

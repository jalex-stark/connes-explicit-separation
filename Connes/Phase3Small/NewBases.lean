import Connes.Phase3Small.Basis
import Connes.Phase3Small.KnotClosed
import Connes.Phase3Small.BendClosed
import Connes.Phase3Small.HalfClosed
import Connes.Phase3Small.FoilClosed
import Connes.Phase3Small.CordClosed
import Connes.Phase3Small.ReedClosed

/-! Alternative representative positions from choices.py. Direct
crossings count once and three-edge routes count three times. -/
namespace MIPStar.Connes.Phase3Small.Choices
open Square
open Duo (Site site number)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Knot

def xs : List ℕ :=
  [9,1,4]

def ys : List ℕ :=
  [0,8,6]

def axesA : List (J × J) :=
  [(2,2),(0,1),(0,2),(1,2),(0,1),(0,2),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]

def axesB : List (J × J) :=
  [(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)]

def cell : List (ℕ × ℕ) :=
  [(9,11),(10,8),(11,6),(1,11),(3,7),(3,6),(5,2),(4,10),(6,6)]

def rowPaths : List (ℕ × ℕ) :=
  [(3,9),(3,9),(1,11),(3,7),(1,11),(3,3),(3,8),(3,9),
    (5,2),(4,10),(5,11),(6,9),(5,11),(4,4),(9,5),(7,10),
    (8,0),(4,10),(9,11),(10,8),(9,11),(10,8),(9,5),(7,10)]

def colPaths : List (ℕ × ℕ) :=
  [(9,11),(1,11),(1,6),(1,6),(10,11),(2,11),(9,6),(3,6),
    (10,8),(2,10),(9,11),(2,11),(11,6),(3,6),(10,8),(1,10),
    (10,8),(3,7),(11,6),(3,6),(7,8),(2,10),(10,11),(2,11)]

def source := Phase3Small.Knot.frame
def frame : Frame where
  w := source.w
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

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

def spec : Basis source .eight where
  frame := frame
  roles := rfl
  left := by decide +kernel
  right := by decide +kernel
  centers := centers
  fits := by decide +kernel

#print axioms spec
end Knot

namespace Bend

def xs : List ℕ :=
  [0,7,9]

def ys : List ℕ :=
  [8,5,0]

def axesA : List (J × J) :=
  [(0,1),(1,2),(0,1),(1,1),(1,1),(1,2),(1,2),(0,1),(0,1),(0,1),(1,1),(0,1)]

def axesB : List (J × J) :=
  [(0,1),(0,1),(0,1),(1,2),(0,1),(0,1),(2,2),(0,1),(0,1),(0,1),(0,1),(0,2)]

def cell : List (ℕ × ℕ) :=
  [(0,8),(0,9),(1,1),(7,10),(11,5),(8,7),(9,8),(9,11),(9,3)]

def rowPaths : List (ℕ × ℕ) :=
  [(0,8),(0,9),(2,11),(1,7),(0,4),(2,11),(0,9),(0,9),
    (9,6),(9,6),(9,11),(5,7),(11,9),(8,3),(7,10),(11,5),
    (7,10),(11,9),(9,8),(9,11),(9,11),(9,11),(7,10),(11,9)]

def colPaths : List (ℕ × ℕ) :=
  [(1,1),(8,7),(1,1),(7,7),(2,4),(11,10),(8,7),(9,3),
    (0,8),(8,10),(0,9),(11,5),(9,11),(9,11),(1,1),(8,7),
    (0,8),(7,10),(3,9),(11,5),(2,4),(11,10),(2,5),(10,11)]

def source := Phase3Small.Bend.frame
def frame : Frame where
  w := source.w
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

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

def spec : Basis source .eight where
  frame := frame
  roles := rfl
  left := by decide +kernel
  right := by decide +kernel
  centers := centers
  fits := by decide +kernel

#print axioms spec
end Bend

namespace Half

def xs : List ℕ :=
  [0,8,5]

def ys : List ℕ :=
  [4,9,0]

def axesA : List (J × J) :=
  [(0,1),(0,1),(0,1),(0,1),(0,2),(0,1),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1)]

def axesB : List (J × J) :=
  [(0,1),(0,1),(0,1),(1,2),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2)]

def cell : List (ℕ × ℕ) :=
  [(0,8),(3,9),(1,1),(8,10),(11,9),(8,7),(10,2),(5,11),(5,7)]

def rowPaths : List (ℕ × ℕ) :=
  [(0,8),(3,9),(2,10),(3,6),(2,10),(0,5),(0,8),(3,9),
    (4,10),(9,0),(10,2),(5,11),(8,4),(8,4),(8,10),(11,5),
    (8,10),(11,9),(10,8),(5,11),(10,8),(5,11),(8,10),(11,9)]

def colPaths : List (ℕ × ℕ) :=
  [(1,1),(8,7),(1,1),(7,7),(3,8),(11,10),(8,7),(9,0),
    (0,8),(8,10),(0,9),(11,9),(3,9),(11,9),(1,1),(8,7),
    (3,8),(7,10),(3,9),(11,9),(2,4),(11,10),(2,5),(10,11)]

def source := Phase3Small.Half.frame
def frame : Frame where
  w := source.w
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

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

def spec : Basis source .eight where
  frame := frame
  roles := rfl
  left := by decide +kernel
  right := by decide +kernel
  centers := centers
  fits := by decide +kernel

#print axioms spec
end Half

namespace Foil

def xs : List ℕ :=
  [0,8,5]

def ys : List ℕ :=
  [4,5,0]

def axesA : List (J × J) :=
  [(0,1),(0,2),(0,1),(0,1),(1,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,1)]

def axesB : List (J × J) :=
  [(0,1),(0,1),(0,1),(1,2),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(1,1)]

def cell : List (ℕ × ℕ) :=
  [(0,8),(0,9),(1,1),(8,10),(11,9),(8,7),(10,2),(5,9),(5,7)]

def rowPaths : List (ℕ × ℕ) :=
  [(0,8),(0,9),(2,10),(1,7),(2,10),(2,5),(0,8),(0,9),
    (9,6),(9,6),(10,2),(5,9),(8,4),(11,9),(8,10),(11,5),
    (8,10),(11,9),(10,8),(9,6),(10,8),(5,7),(8,10),(11,9)]

def colPaths : List (ℕ × ℕ) :=
  [(1,1),(8,7),(1,1),(7,7),(3,8),(11,10),(8,7),(9,0),
    (0,8),(8,10),(0,9),(11,9),(3,9),(11,9),(1,1),(8,7),
    (3,8),(7,10),(3,9),(11,9),(2,4),(11,10),(6,9),(6,9)]

def source := Phase3Small.Foil.frame
def frame : Frame where
  w := source.w
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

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

def spec : Basis source .seven where
  frame := frame
  roles := rfl
  left := by decide +kernel
  right := by decide +kernel
  centers := centers
  fits := by decide +kernel

#print axioms spec
end Foil

namespace Cord

def xs : List ℕ :=
  [9,2,8]

def ys : List ℕ :=
  [11,10,3]

def axesA : List (J × J) :=
  [(1,2),(2,2),(0,1),(0,2),(0,1),(0,1),(0,1),(1,2),(0,1),(0,1),(2,2),(1,2)]

def axesB : List (J × J) :=
  [(0,2),(0,2),(1,2),(0,1),(1,2),(2,2),(0,1),(0,2),(0,1),(1,1),(0,1),(0,1)]

def cell : List (ℕ × ℕ) :=
  [(9,11),(7,8),(9,6),(2,11),(2,10),(3,3),(5,0),(8,10),(8,3)]

def rowPaths : List (ℕ × ℕ) :=
  [(2,4),(3,9),(3,6),(3,6),(2,11),(2,10),(2,2),(3,9),
    (5,2),(8,10),(6,11),(8,7),(6,11),(8,4),(11,10),(9,3),
    (5,0),(8,10),(9,11),(7,8),(7,1),(7,1),(11,10),(9,6)]

def colPaths : List (ℕ × ℕ) :=
  [(9,11),(8,0),(11,6),(6,3),(2,11),(5,0),(9,6),(3,3),
    (2,10),(8,10),(5,0),(5,0),(11,6),(3,3),(7,8),(8,10),
    (9,8),(0,4),(3,3),(3,3),(7,8),(2,10),(9,11),(2,11)]

def source := Phase3Small.Cord.frame
def frame : Frame where
  w := source.w
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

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

def spec : Basis source .seven where
  frame := frame
  roles := rfl
  left := by decide +kernel
  right := by decide +kernel
  centers := centers
  fits := by decide +kernel

#print axioms spec
end Cord

namespace Reed

def xs : List ℕ :=
  [9,2,8]

def ys : List ℕ :=
  [11,10,3]

def axesA : List (J × J) :=
  [(1,2),(2,2),(0,1),(0,2),(0,1),(0,1),(0,1),(1,2),(0,1),(0,1),(2,2),(1,2)]

def axesB : List (J × J) :=
  [(0,2),(0,2),(1,2),(0,1),(1,2),(2,2),(0,1),(0,2),(0,1),(1,1),(0,1),(0,1)]

def cell : List (ℕ × ℕ) :=
  [(9,11),(7,8),(9,6),(2,11),(2,10),(3,3),(5,0),(8,10),(8,3)]

def rowPaths : List (ℕ × ℕ) :=
  [(2,4),(3,9),(3,6),(3,6),(2,11),(2,10),(2,2),(3,9),
    (5,2),(8,10),(6,11),(8,7),(6,11),(8,4),(11,10),(9,3),
    (5,0),(8,10),(9,11),(7,8),(7,1),(7,1),(11,10),(9,6)]

def colPaths : List (ℕ × ℕ) :=
  [(9,11),(8,0),(11,6),(6,3),(2,11),(5,0),(9,6),(3,3),
    (2,10),(8,10),(5,0),(5,0),(11,6),(3,3),(7,8),(8,10),
    (9,8),(0,4),(3,3),(3,3),(7,8),(2,10),(9,11),(2,11)]

def source := Phase3Small.Reed.frame
def frame : Frame where
  w := source.w
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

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

def spec : Basis source .seven where
  frame := frame
  roles := rfl
  left := by decide +kernel
  right := by decide +kernel
  centers := centers
  fits := by decide +kernel

#print axioms spec
end Reed

end MIPStar.Connes.Phase3Small.Choices

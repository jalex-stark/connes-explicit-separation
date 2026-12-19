import Connes.Phase3Small.PearlClosed
import Connes.Phase3Small.Weighted

namespace MIPStar.Connes.Phase3Small.Choices
open Square
open Duo (Site site number)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Pearl

def xs : List ℕ :=
  [3,11,5]

def ys : List ℕ :=
  [2,9,3]

def axesA : List (J × J) :=
  [(0,1),(1,2),(1,1),(0,1),(0,2),(0,1),(1,2),(1,1),(1,1),(0,1),(0,2),(0,1)]

def axesB : List (J × J) :=
  [(0,0),(0,1),(0,1),(0,1),(0,2),(0,1),(2,2),(0,2),(0,2),(0,1),(1,2),(0,1)]

def cell : List (ℕ × ℕ) :=
  [(3,8),(3,9),(3,7),(11,10),(11,9),(6,1),(10,2),(5,9),(9,11)]

def rowPaths : List (ℕ × ℕ) :=
  [(3,8),(3,9),(0,0),(3,7),(0,5),(0,5),(3,8),(3,9),
    (4,10),(9,6),(10,2),(5,9),(11,9),(6,11),(11,5),(11,5),
    (11,9),(11,9),(10,8),(5,5),(10,8),(9,11),(11,10),(11,9)]

def colPaths : List (ℕ × ℕ) :=
  [(0,9),(0,9),(1,7),(11,1),(3,8),(11,10),(3,7),(6,1),
    (0,8),(10,2),(0,9),(11,9),(9,11),(9,11),(3,7),(10,11),
    (3,8),(10,2),(3,9),(11,9),(11,10),(4,2),(1,7),(6,1)]

def source := Phase3Small.Pearl.frame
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
end Pearl

end MIPStar.Connes.Phase3Small.Choices

namespace MIPStar.Connes.Phase3Small.Pearl
open Crown
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def basis : Basis frame .seven := Choices.Pearl.spec

theorem weighted_of {r b : ℕ} (f : Weft.Forces PearlPayload.board b)
    (h : ¬ Witness (tiny r)) : Duo.Result small 50 53 (2*r+2*b+75) := by
  have e : Weighted.bits .seven r b = 2*r+2*b+75 := by
    simp only [Weighted.bits,Weighted.budget,Weighted.reserve,Weighted.precision]
    omega
  exact e ▸ Weighted.code (e:=enc) (s:=sheet) (o:=PearlPayload.board)
    (b:=b) (r:=r) basis layout f h wins

theorem weighted : Duo.Result small 50 53 577 :=
  weighted_of (b:=59) (r:=192) PearlPayload.forces Carry.no

#print axioms basis
#print axioms weighted
end MIPStar.Connes.Phase3Small.Pearl

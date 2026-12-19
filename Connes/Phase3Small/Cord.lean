import Connes.Phase3Small.Sharp
import Connes.Phase3Small.CordPayload

/-! Placement and encoding data generated from Cord.json by emit.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Cord
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def rows : List J :=
  [1,1,1,1,2,2,2,0,2,0,0,0]

def cols : List J :=
  [0,2,0,2,1,0,2,1,1,2,1,0]

def xs : List ℕ :=
  [9,2,4]

def ys : List ℕ :=
  [11,10,3]

def axesA : List (J × J) :=
  [(1,2),(2,2),(0,1),(0,2),(0,1),(0,1),(0,1),(1,2),(0,1),(0,1),(2,2),(1,2)]

def axesB : List (J × J) :=
  [(0,2),(0,2),(1,2),(0,1),(1,2),(2,2),(0,1),(0,2),(0,1),(1,1),(0,1),(0,1)]

def cell : List (ℕ × ℕ) :=
  [(9,11),(7,8),(9,6),(2,11),(2,10),(3,3),(5,2),(8,10),(6,6)]

def rowPaths : List (ℕ × ℕ) :=
  [(2,4),(3,9),(3,6),(3,6),(2,11),(2,10),(2,2),(3,9),
    (5,2),(8,10),(6,11),(8,7),(6,11),(8,4),(11,10),(9,3),
    (5,0),(8,10),(9,11),(7,8),(7,1),(7,1),(11,10),(9,6)]

def colPaths : List (ℕ × ℕ) :=
  [(9,11),(5,2),(11,6),(6,6),(2,11),(5,2),(9,6),(3,3),
    (2,10),(8,10),(5,2),(5,2),(11,6),(3,3),(7,8),(8,10),
    (9,8),(0,4),(3,3),(3,3),(7,8),(2,10),(9,11),(2,11)]

def leftList : List (Option (Fin 40)) :=
  [some 13,some 0,some 11,some 33,some 38,some 28,none,some 18,
    some 0,some 3,some 1,some 31,some 35,some 12,some 14,some 30,
    some 32,some 0,some 5,some 17,some 6,some 27,some 16,some 0,
    some 2,some 0,some 4,some 0,some 8,some 25,some 34,none,
    some 7,some 19,some 0,some 20,some 24,some 29,some 15,some 23,
    some 10,some 39,some 9,some 36,some 22,some 37,some 21,some 26]

def rightList : List (Option (Fin 42 ⊕ Fin 40)) :=
  [some (.inl 33),some (.inl 5),some (.inl 12),some (.inl 37),some (.inl 41),
    some (.inl 19),some (.inl 31),none,none,some (.inl 10),
    some (.inl 4),none,some (.inl 17),some (.inl 1),some (.inl 7),
    some (.inl 21),some (.inl 2),some (.inl 14),some (.inl 20),some (.inl 24),
    some (.inl 8),none,some (.inl 13),some (.inl 36),some (.inl 3),
    some (.inl 39),some (.inl 32),some (.inl 23),some (.inl 35),some (.inl 11),
    none,some (.inl 26),none,some (.inl 18),some (.inl 29),
    some (.inl 16),some (.inl 27),some (.inl 15),some (.inl 40),some (.inl 34),
    some (.inl 30),some (.inl 28),some (.inl 22),some (.inl 25),some (.inl 6),
    some (.inl 9),some (.inl 38),some (.inl 0)]

def first : List ℕ :=
  [8,10,24,9,26,18,20,32,28,42,40,2,13,0,14,38,22,19,7,33,
    35,46,44,39,36,29,47,21,5,37,15,11,16,3,30,12,43,45,4,41]

def last : List ℕ :=
  [47,13,16,24,10,1,44,14,20,45,9,29,2,22,17,37,35,12,33,5,18,
    15,42,27,19,43,31,36,41,34,40,6,26,0,39,28,23,3,46,25,38,4]

def copies : List ℕ :=
  [25,27,8,25,8,23,8,8,8,23,23,23,23,8,1,27,1,8,1,1,
    8,34,8,17,34,34,34,34,17,17,8,8,8,8,8,8,8,8,8,8,
    8,8]

def parts : List (Option J) :=
  [none,some 1,none,none,none,none,none,none,none,none,
    none,none,none,none,none,none,none,some 2,none,none,
    none,none,none,some 0,none,some 0,none,some 1,none,none,
    none,none,none,none,some 2,none,none,none,none,none,
    none,none,none,none,none,none,none,none]

def linkList : List ℕ :=
  [0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,0,0,10,
    0,44,0,18,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0]

def flipList : List ℕ :=
  [1,27]

def mirrorList : List ℕ :=
  []

def readA : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,2,0),(0,2,1),(0,2,2),
    (0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),
    (1,1,0),(1,1,1),(1,1,2),(1,1,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),
    (2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(2,3,1),
    (2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),
    (3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3),
    (0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,2,0),(0,2,1),(0,2,2),
    (0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),
    (1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),
    (1,3,2),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,2),(2,2,0),(2,2,1),
    (2,2,2),(2,2,3),(2,3,0),(2,3,1),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),
    (3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(0,0,0),
    (0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),
    (0,2,1),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),
    (1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),
    (1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),
    (2,1,2),(2,1,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),
    (3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3)]

def readB : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),
    (0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),
    (1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),
    (1,2,3),(1,3,0),(2,0,0),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),
    (2,2,2),(2,2,3),(2,3,0),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),
    (3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),
    (3,3,3),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),
    (0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),
    (1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(2,0,0),(2,0,1),
    (2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),
    (2,2,3),(2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),
    (3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,3,0),(3,3,1),(3,3,2),(3,3,3),
    (0,0,0),(0,0,0),(0,0,0),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),
    (0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),
    (1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),
    (2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),
    (2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),
    (3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),
    (3,3,3),(0,0,0),(0,0,0)]

def indexA : List (Fin 54) :=
  [0,1,2,3,4,5,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
    18,19,20,21,14,15,16,17,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,
    38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,0,1,2,3,4,5,5,4,
    6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,26,27,27,
    28,29,30,31,32,32,33,33,34,35,36,37,38,39,38,39,40,41,42,43,44,45,46,47,
    48,49,50,51,52,52,52,52,0,1,2,3,4,5,6,7,8,9,9,8,10,11,12,13,
    14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,
    34,35,36,37,30,31,32,33,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]

def indexB : List (Fin 55) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,
    24,25,26,27,28,28,28,28,29,29,29,29,30,31,32,33,34,35,36,37,38,38,38,38,
    39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,0,1,2,3,4,5,6,7,
    8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,20,21,22,23,16,17,18,19,
    24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,
    48,48,48,48,49,50,51,52,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,
    13,14,15,16,17,18,19,20,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,
    29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52]

def frame : Frame where
  w := ⟨fun u => rows.getD (number u) 0,fun v => cols.getD (number v) 0⟩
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

def p : Plan 40 42 where
  left u := leftList.getD (code u) none
  right v := rightList.getD (code v) none
  x i := atSlot (first.getD i.val 0)
  y j := atSlot (last.getD j.val 0)
  pass i j := atSlot (if i = 0 then copies.getD j.val 0 else first.getD i.val 0)
  mirror _ := atSlot 0

def sheet : Shard.Sheet 40 42 where
  p := p
  part u := parts.getD (code u) none
  tag u := atSlot (linkList.getD (code u) 0)
  bit u j := if code u ∈ mirrorList then Shard.clip (parts.getD (code u) none) j
    else if code u ∈ flipList then
      (if Win.sign j 0 then 0 else 1)
    else Shard.clip (some 0) j

def pos (x : J) (a : Reply) : ℕ :=
  64*x.val + 16*a.1.val + 4*a.2.1.val + a.2.2.val

def enc : Code 54 55 where
  a x i := readA.getD (54*x.val+i.val) (0,0,0)
  b y j := readB.getD (55*y.val+j.val) (0,0,0)
  encA x a := indexA.getD (pos x a) 0
  encB y b := indexB.getD (pos y b) 0

theorem layout : Valid sheet frame CordPayload.board :=
  validate sheet frame CordPayload.board
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem left_ok : Code.leftOK frame sheet enc := by decide +kernel
theorem right_ok : Code.rightOK frame sheet enc := by decide +kernel

/-- The explicit three-question game with compressed inner reports. -/
def small := Code.game frame sheet enc CordPayload.board

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have h := Double.transfer CordPayload.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Code.co left_ok right_ok v.base.nontrivial v.base.central h

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 54 55 (2*r+146) := by
  rw [show 2*r+146 = Sharp.bits r 34 by unfold Sharp.bits Sharp.budget; omega]
  exact Sharp.code centers layout CordPayload.forces h wins

#print axioms centers
#print axioms layout
#print axioms left_ok
#print axioms right_ok
#print axioms wins
#print axioms at_threshold
end MIPStar.Connes.Phase3Small.Cord

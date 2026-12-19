import Connes.Phase3Small.Coding
import Connes.SaberBoard

/-! Placement and encoding data generated from ../Partial/half3.json by emit.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Half
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def rows : List J :=
  [0,0,0,0,2,2,1,1,1,2,2,1]

def cols : List J :=
  [2,2,0,2,0,1,1,2,0,1,0,1]

def xs : List ℕ :=
  [0,7,4]

def ys : List ℕ :=
  [4,5,0]

def axesA : List (J × J) :=
  [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1)]

def axesB : List (J × J) :=
  [(0,1),(0,1),(0,1),(1,2),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2)]

def cell : List (ℕ × ℕ) :=
  [(0,8),(0,9),(1,1),(8,10),(11,5),(8,7),(4,10),(9,6),(9,0)]

def rowPaths : List (ℕ × ℕ) :=
  [(0,8),(0,9),(2,10),(2,11),(2,10),(2,11),(0,8),(0,9),
    (4,10),(9,6),(10,2),(9,11),(8,4),(8,4),(8,10),(11,5),
    (8,10),(11,9),(10,8),(9,11),(10,8),(9,11),(8,10),(11,9)]

def colPaths : List (ℕ × ℕ) :=
  [(1,1),(8,7),(1,1),(7,7),(3,8),(11,10),(8,7),(9,0),
    (0,8),(8,10),(0,9),(11,5),(3,9),(11,5),(1,1),(8,7),
    (3,8),(7,10),(3,9),(11,5),(2,4),(11,10),(2,5),(9,6)]

def leftList : List (Option (Fin 40)) :=
  [some 0,some 20,some 16,some 0,some 39,some 9,some 14,some 31,
    none,some 1,some 0,some 36,some 29,some 12,some 27,some 32,
    some 15,some 25,some 13,some 33,some 26,some 18,some 7,some 22,
    some 3,some 38,some 0,some 21,some 6,some 28,some 0,some 2,
    none,some 35,some 5,some 0,some 8,some 17,some 4,some 30,
    some 23,some 37,some 24,some 34,some 0,some 11,some 10,some 19]

def rightList : List (Option (Fin 39 ⊕ Fin 40)) :=
  [some (.inl 8),some (.inl 5),some (.inl 11),some (.inl 30),none,
    some (.inl 10),some (.inl 24),some (.inl 28),some (.inl 22),none,
    some (.inl 20),some (.inl 38),some (.inl 14),some (.inl 26),some (.inl 0),
    none,none,some (.inl 34),some (.inl 4),none,
    none,some (.inl 17),some (.inl 19),some (.inl 2),some (.inl 9),
    some (.inl 29),some (.inl 32),some (.inl 33),some (.inl 15),some (.inl 21),
    some (.inl 37),some (.inl 27),some (.inl 36),some (.inl 13),some (.inl 16),
    none,none,some (.inl 18),some (.inl 3),some (.inl 12),
    some (.inl 35),some (.inl 1),some (.inl 25),some (.inl 23),some (.inl 7),
    some (.inl 6),none,some (.inl 31)]

def first : List ℕ :=
  [3,9,31,24,38,34,28,22,36,5,46,45,13,18,6,16,2,37,21,47,
    1,27,23,40,42,17,20,14,29,12,39,7,15,19,43,33,11,41,25,4]

def last : List ℕ :=
  [14,41,23,38,18,1,45,44,0,24,5,2,39,33,12,28,34,21,37,22,10,
    29,8,43,6,42,13,31,7,25,3,47,26,27,17,40,32,30,11]

def copies : List ℕ :=
  [10,35,3,3,3,3,10,26,3,26,3,35,3,0,35,35,3,0,0,3,
    44,30,44,30,44,44,30,30,30,3,3,3,3,3,3,3,3,3,3]

def parts : List (Option J) :=
  [some 1,none,none,none,none,none,none,none,none,none,
    some 0,none,none,none,none,none,none,none,none,none,
    none,none,none,none,none,none,some 0,none,none,none,
    some 2,none,none,none,none,some 1,none,none,none,none,
    none,none,none,none,some 2,none,none,none]

def linkList : List ℕ :=
  [5,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,38,0,0,0,22,0,0,0,0,39,0,0,0,0,0,0,0,0,22,0,0,0]

def flipList : List ℕ :=
  [0,35]

def readA : List Reply :=
  [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),
    (0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),
    (1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),
    (1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),
    (2,2,2),(2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),
    (3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),
    (3,3,1),(3,3,2),(3,3,3),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),
    (0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),
    (0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),
    (1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),
    (2,0,1),(2,0,2),(2,0,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(3,0,0),(3,0,1),
    (3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,3,0),
    (3,3,1),(3,3,2),(3,3,3),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,0),(0,1,1),
    (0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(1,0,0),
    (1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),
    (1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),
    (2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),
    (2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,1,0),(3,1,1),(3,1,2),
    (3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3)]

def readB : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),
    (0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,1,0),
    (1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,1),
    (1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,2,0),(2,2,1),
    (2,2,2),(2,2,3),(2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),
    (3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),
    (3,3,0),(0,0,0),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),
    (0,2,3),(0,3,0),(1,0,0),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),
    (1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),
    (2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),
    (2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),
    (3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),
    (3,3,2),(3,3,3),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),
    (0,1,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(1,0,0),(1,1,0),(1,1,1),
    (1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),
    (1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),
    (2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),
    (3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,3,0),
    (3,3,1),(3,3,2),(3,3,3)]

def indexA : List (Fin 57) :=
  [0,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
    22,23,24,25,26,27,28,29,30,30,30,30,31,32,33,34,35,35,36,36,37,38,39,40,
    41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,0,1,2,3,4,5,6,7,
    8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,32,33,34,35,36,37,38,39,36,37,38,39,40,41,42,43,44,45,46,47,
    48,49,49,48,50,51,52,53,0,0,0,0,1,2,3,4,5,6,7,8,9,10,9,10,
    11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,
    35,36,37,38,39,40,41,42,43,44,44,43,45,46,47,48,49,50,51,52,53,54,55,56]

def indexB : List (Fin 55) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,16,16,16,17,18,19,20,
    21,22,23,24,25,26,27,28,29,30,31,32,33,33,33,33,34,35,36,37,38,39,40,41,
    42,43,44,45,46,47,48,49,50,51,52,53,54,54,54,54,0,0,0,0,1,2,3,4,
    5,6,7,8,9,9,9,9,10,10,10,10,11,12,13,14,15,16,17,18,19,20,21,22,
    23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,
    47,48,49,50,51,52,53,54,0,1,2,3,4,5,6,7,8,9,10,11,12,12,12,12,
    13,13,13,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,
    34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,50,50,50,51,52,53,54]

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

def p : Plan 40 39 where
  left u := leftList.getD (code u) none
  right v := rightList.getD (code v) none
  x i := atSlot (first.getD i.val 0)
  y j := atSlot (last.getD j.val 0)
  pass i j := atSlot (if i = 0 then copies.getD j.val 0 else first.getD i.val 0)
  mirror _ := atSlot 0

def sheet : Shard.Sheet 40 39 where
  p := p
  part u := parts.getD (code u) none
  tag u := atSlot (linkList.getD (code u) 0)
  bit u j := if code u ∈ flipList then
      (if Win.sign j 0 then 0 else 1)
    else Shard.clip (some 0) j

def pos (x : J) (a : Reply) : ℕ :=
  64*x.val + 16*a.1.val + 4*a.2.1.val + a.2.2.val

def enc : Code 57 55 where
  a x i := readA.getD (57*x.val+i.val) (0,0,0)
  b y j := readB.getD (55*y.val+j.val) (0,0,0)
  encA x a := indexA.getD (pos x a) 0
  encB y b := indexB.getD (pos y b) 0

theorem layout : Valid sheet frame Saber.Balance.board :=
  validate sheet frame Saber.Balance.board
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem left_ok : Code.leftOK frame sheet enc := by decide +kernel
theorem right_ok : Code.rightOK frame sheet enc := by decide +kernel

/-- The explicit three-question game with compressed inner reports. -/
def small := Code.game frame sheet enc Saber.Balance.board

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have h := Double.transfer Saber.Balance.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Code.co left_ok right_ok v.base.nontrivial v.base.central h

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 57 55 (2*r+228) := by
  rw [show 2*r+228 = Double.bits r 59 by unfold Double.bits Double.budget; omega]
  exact Code.close centers layout Saber.Balance.forces h wins

#print axioms centers
#print axioms layout
#print axioms left_ok
#print axioms right_ok
#print axioms wins
#print axioms at_threshold
end MIPStar.Connes.Phase3Small.Half

import Connes.Phase3Small.RelayResult
import Connes.Phase3Small.LarkPayload

/-! Placement and encoding data generated from Lark.json by maskgen.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Lark
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384

def rows : List J :=
  [1,1,1,1,1,2,2,0,2,0,0,0]

def cols : List J :=
  [0,2,0,2,1,0,2,1,1,2,1,0]

def xs : List ℕ :=
  [9,2,6]

def ys : List ℕ :=
  [11,10,3]

def axesA : List (J × J) :=
  [(1,2),(2,2),(0,1),(2,2),(2,2),(0,1),(0,1),(1,2),(1,2),(0,1),(2,2),(1,2)]

def axesB : List (J × J) :=
  [(0,0),(0,0),(1,2),(0,1),(1,2),(2,2),(1,1),(0,2),(0,1),(1,1),(0,1),(0,1)]

def cell : List (ℕ × ℕ) :=
  [(9,0),(7,8),(7,3),(2,2),(2,4),(2,3),(5,11),(8,4),(6,3)]

def rowPaths : List (ℕ × ℕ) :=
  [(2,4),(3,9),(3,6),(3,6),(2,2),(2,4),(2,3),(2,3),
    (3,6),(3,6),(5,2),(8,7),(5,11),(8,4),(7,7),(7,1),
    (8,4),(6,3),(9,0),(7,8),(7,1),(7,1),(7,10),(7,1)]

def colPaths : List (ℕ × ℕ) :=
  [(9,0),(9,0),(7,3),(7,3),(2,2),(5,11),(7,3),(2,3),
    (0,4),(6,4),(5,11),(5,11),(3,3),(3,3),(7,8),(8,4),
    (7,8),(0,4),(3,3),(3,3),(7,8),(2,4),(9,0),(2,2)]

def leftList : List (Option (Fin 40)) :=
  [some 13,none,none,some 23,some 38,some 20,some 18,some 10,
    some 32,some 24,some 1,some 0,some 39,some 12,some 14,some 34,
    some 31,some 35,some 6,some 37,some 7,some 27,some 17,some 0,
    some 2,some 5,some 11,some 0,some 3,some 25,some 21,some 0,
    some 8,some 33,some 0,some 9,some 0,some 28,some 30,some 15,
    some 29,some 19,some 4,some 36,some 22,some 0,some 16,some 26]

def rightList : List (Option (Fin 42 ⊕ Fin 40)) :=
  [some (.inl 39),some (.inl 22),some (.inl 12),some (.inl 38),some (.inl 36),
    none,some (.inl 22),some (.inl 31),some (.inl 40),some (.inl 10),
    some (.inl 4),none,some (.inl 18),some (.inl 1),some (.inl 24),
    some (.inl 23),some (.inl 2),some (.inl 17),some (.inl 16),some (.inl 7),
    some (.inl 8),some (.inl 3),some (.inl 33),some (.inl 13),some (.inl 19),
    none,some (.inl 14),some (.inl 37),some (.inl 32),some (.inl 11),
    some (.inl 6),some (.inl 26),some (.inl 20),none,some (.inl 21),
    some (.inl 29),some (.inl 34),some (.inl 15),some (.inl 41),some (.inl 27),
    some (.inl 28),some (.inl 35),some (.inl 30),some (.inl 25),none,
    some (.inl 5),some (.inl 9),some (.inl 0)]

def first : List ℕ :=
  [11,10,24,28,42,25,18,20,32,35,7,26,13,0,14,39,46,22,6,41,
    5,30,44,3,9,29,47,21,37,40,38,16,8,33,15,17,43,19,4,12]

def last : List ℕ :=
  [47,13,16,21,10,45,30,19,20,46,9,29,2,23,26,37,18,17,12,24,32,
    34,1,15,14,43,31,39,40,35,42,7,28,22,36,41,4,27,3,0,8,38]

def copies : List ℕ :=
  [11,36,34,11,23,11,23,11,45,23,11,23,23,11,27,27,27,11,11,36,
    36,31,34,34,11,11,31,34,34,31,31,11,11,11,11,11,11,11,11,11,
    11,11]

def parts : List (Option J) :=
  [none,none,none,none,none,none,none,none,none,none,
    none,none,none,none,none,none,none,none,none,none,
    none,none,none,some 0,none,none,none,some 1,none,none,
    none,some 2,none,none,some 2,none,some 1,none,none,none,
    none,none,none,none,none,some 0,none,none]

def linkList : List ℕ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,
    0,0,0,17,0,0,0,43,0,0,43,0,12,0,0,0,0,0,0,0,0,21,0,0]

def flipList : List ℕ :=
  [27,36]

def mirrorList : List ℕ :=
  []

def tags : List I :=
  [0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,
    0,1,0,1,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,0,0,0,
    0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,
    0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,
    0,1,2,3,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,
    0,1,2,3,0,1,2,3,0,1,2,3,0,0,0,0,0,1,2,3,0,1,2,3,
    0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,
    0,1,2,3,0,1,2,3,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,3]

def readA : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,0),(0,3,0),(0,3,1),(0,3,2),
    (0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),
    (1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),
    (2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(2,3,1),
    (2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),
    (3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(0,0,0),(0,0,1),(0,0,2),(0,0,3),
    (0,1,0),(0,1,1),(0,1,2),(0,1,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),
    (1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,2),
    (2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),
    (2,2,1),(2,2,2),(2,2,3),(2,3,0),(2,3,1),(3,0,0),(3,0,1),(3,0,2),(3,0,3),
    (3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),
    (3,3,1),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),
    (0,2,0),(0,2,1),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,1,0),
    (1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,1),
    (1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),
    (2,1,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,2),(3,2,0),(3,2,1),
    (3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3)]

def readB : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),
    (0,2,1),(0,2,2),(0,2,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,2,0),(1,2,1),
    (1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),
    (2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(3,0,0),
    (3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),
    (3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3),(0,0,0),(0,0,1),(0,0,2),
    (0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),
    (0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),
    (1,1,1),(1,1,2),(1,1,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,3,0),
    (2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),
    (3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),
    (3,3,3),(0,0,0),(0,0,0),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,0),
    (0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),
    (1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(2,0,0),(2,0,1),(2,0,2),
    (2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),
    (2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,1,0),(3,1,1),(3,1,2),(3,1,3),
    (3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3),(0,0,0)]

def indexA : List (Fin 50) :=
  [0,1,2,3,4,4,4,4,5,5,5,5,6,7,8,9,10,11,12,13,14,15,16,17,
    14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,
    38,39,40,41,42,43,44,45,46,47,48,49,38,39,40,41,0,1,2,3,4,5,6,7,
    4,5,6,7,0,1,2,3,8,9,10,11,12,13,14,15,16,17,18,19,20,20,21,21,
    22,23,24,25,26,27,28,29,30,31,32,33,34,35,34,35,36,37,38,39,40,41,42,43,
    44,45,46,47,48,49,49,48,0,1,2,3,4,5,6,7,8,9,9,8,10,11,12,13,
    14,15,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,
    32,33,34,35,28,29,30,31,36,37,38,39,40,40,41,41,42,43,44,45,46,47,48,49]

def indexB : List (Fin 51) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,8,9,10,11,12,13,14,15,12,13,14,15,
    16,17,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,34,34,34,
    35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,0,1,2,3,4,5,6,7,
    8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,20,21,22,23,16,17,18,19,
    24,25,26,27,28,28,28,28,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,
    41,42,43,44,45,46,47,48,0,1,2,3,4,4,4,4,5,6,7,8,9,10,11,12,
    13,14,15,16,17,18,19,20,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,
    29,30,31,32,33,34,35,36,37,37,37,37,38,39,40,41,42,43,44,45,46,47,48,49]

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

def classesA : List Label :=
  [(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(false,true),(true,true),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(true,false),(false,false),(false,false),(false,true),(false,true),(false,false),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(false,true),(false,false),(false,false),(false,true),(true,false),(true,true)]

def classesB : List Label :=
  [(false,false),(false,true),(true,false),(true,false),(false,false),(false,false),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(false,true),(false,false),
    (false,false),(false,true),(false,false),(true,true),(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(false,false),(false,true),(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true)]

def extraA : List (J × ℕ × ℕ) :=
  [(0,0,0),(0,2,11),(0,0,0),(0,2,2),(0,0,0),(0,0,0),
    (0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]

def extraB : List (J × ℕ × ℕ) :=
  [(2,5,11),(2,6,3),(0,0,0),(0,0,0),(0,0,0),(0,0,0),
    (0,9,3),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]

def mask : Mask where
  p := frame
  left u i := classesA.getD (4*number u+i.val) (false,false)
  right v i := classesB.getD (4*number v+i.val) (false,false)
  broadA := by decide +kernel
  broadB := by decide +kernel

theorem paths : mask.Paths centers := by
  have a : ∀ (i : J) (b l : I), let t := extraA.getD (number (i,b)) (0,0,0);
    mask.first centers (i,b) l t.1 (site t.2.1) (site t.2.2) := by decide +kernel
  have b : ∀ (j : J) (c l : I), let t := extraB.getD (number (j,c)) (0,0,0);
    mask.last centers (j,c) l t.1 (site t.2.1) (site t.2.2) := by decide +kernel
  exact ⟨fun u i => ⟨_,_,_,a u.1 u.2 i⟩,fun v i => ⟨_,_,_,b v.1 v.2 i⟩⟩

theorem fits : Fits centers .seven := by decide +kernel

def p : Plan 40 42 where
  left u := leftList.getD (code u) none
  right v := rightList.getD (code v) none
  x i := atSlot (first.getD i.val 0)
  y j := atSlot (last.getD j.val 0)
  pass i j := atSlot (if i = 38 ∧ j = 22 then 7 else if i = 0 then copies.getD j.val 0 else first.getD i.val 0)
  mirror _ := atSlot 0

def prior : Shard.Sheet 40 42 where
  p := p
  part u := parts.getD (code u) none
  tag u := atSlot (linkList.getD (code u) 0)
  bit u j := if code u ∈ mirrorList then Shard.clip (parts.getD (code u) none) j
    else if code u ∈ flipList then
      (if Win.sign j 0 then 0 else 1)
    else Shard.clip (some 0) j

def sheet : Relay 40 42 where
  p := p
  left := prior.read
  right v i := tags.getD (4*code v+i.val) 0
  via i j := if i = 38 ∧ j = 22 then atSlot 6 else prior.tag (p.pass i j)
  row i j := if i = 38 ∧ j = 22 then Shard.clip (some 2) else prior.read (p.pass i j)
  col i j := if i = 38 ∧ j = 22 then Shard.clip (some 1) else prior.bit (p.pass i j)

def pos (x : J) (a : Reply) : ℕ :=
  64*x.val + 16*a.1.val + 4*a.2.1.val + a.2.2.val

def enc : Relay.Code 50 51 where
  a x i := readA.getD (50*x.val+i.val) (0,0,0)
  b y j := readB.getD (51*y.val+j.val) (0,0,0)
  encA x a := indexA.getD (pos x a) 0
  encB y b := indexB.getD (pos y b) 0

theorem layout : Relay.Valid sheet mask LarkPayload.board :=
  Relay.validate sheet mask LarkPayload.board
    (by decide +kernel)

theorem left_ok : Relay.Code.leftOK mask sheet enc := by decide +kernel
theorem right_ok : Relay.Code.rightOK mask sheet enc := by decide +kernel

/-- The explicit three-question game with compressed inner reports. -/
def small := Relay.Code.game mask sheet enc LarkPayload.board

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have h := Double.transfer LarkPayload.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Relay.Code.co left_ok right_ok v.base.nontrivial v.base.central h

theorem weighted_of {r b : ℕ} (f : Weft.Forces LarkPayload.board b)
    (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 51 (Weighted.bits .seven r b) :=
  Relay.code centers paths fits layout f h wins

theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 51 (Weighted.bits .seven r 34) :=
  weighted_of LarkPayload.forces h

#print axioms paths
#print axioms fits
#print axioms weighted_of
#print axioms centers
#print axioms layout
#print axioms left_ok
#print axioms right_ok
#print axioms wins
#print axioms at_threshold
end MIPStar.Connes.Phase3Small.Lark

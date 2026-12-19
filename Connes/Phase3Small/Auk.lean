import Connes.Phase3Small.SpurBound
import Connes.Phase3Small.LoftCheck
import Connes.Phase3Small.AukPayload

/-! Placement and encoding data generated from Auk.json by auk.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Auk
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def rows : List J :=
  [1,0,1,1,1,2,2,0,2,0,0,0]

def cols : List J :=
  [0,2,0,2,1,0,2,1,1,2,1,0]

def xs : List ℕ :=
  [9,2,6]

def ys : List ℕ :=
  [11,10,3]

def axesA : List (J × J) :=
  [(1,2),(2,2),(0,1),(2,2),(2,2),(0,1),(0,2),(1,2),(1,2),(0,2),(2,2),(1,2)]

def axesB : List (J × J) :=
  [(0,0),(0,0),(1,2),(0,1),(1,2),(2,2),(1,1),(0,2),(0,1),(1,1),(1,0),(0,1)]

def cell : List (ℕ × ℕ) :=
  [(9,11),(7,8),(9,3),(2,11),(2,10),(3,3),(6,11),(8,4),(8,3)]

def rowPaths : List (ℕ × ℕ) :=
  [(2,4),(3,9),(7,1),(7,1),(2,11),(2,10),(3,9),(3,9),
    (3,6),(3,6),(6,11),(8,7),(6,11),(8,3),(11,10),(9,3),
    (8,10),(8,3),(9,11),(9,3),(7,1),(7,1),(11,10),(7,1)]

def colPaths : List (ℕ × ℕ) :=
  [(9,11),(9,11),(7,3),(7,3),(2,11),(5,11),(9,3),(3,3),
    (2,10),(8,4),(5,11),(5,11),(3,3),(3,3),(7,8),(8,4),
    (9,8),(0,4),(3,3),(3,3),(2,10),(7,8),(9,11),(2,11)]

def leftList : List (Option (Fin 39)) :=
  [some 30,some 21,some 9,some 0,some 16,some 0,some 28,some 18,
    none,some 22,some 1,some 0,some 37,some 10,some 12,some 32,
    some 11,some 33,some 5,some 35,some 6,some 25,some 15,some 0,
    some 2,some 38,some 31,some 0,some 3,some 23,some 19,some 0,
    some 7,some 29,some 0,some 36,some 8,some 26,some 0,some 13,
    some 27,some 17,some 4,some 34,some 20,some 0,some 14,some 24]

def rightList : List (Option (Fin 48 ⊕ Fin 39)) :=
  [some (.inl 40),some (.inl 5),none,some (.inl 33),some (.inl 18),
    some (.inl 38),some (.inl 24),some (.inl 31),some (.inl 32),some (.inl 10),
    some (.inl 4),some (.inl 36),some (.inl 30),some (.inl 1),none,
    some (.inl 23),some (.inl 2),some (.inl 17),some (.inl 16),some (.inl 7),
    some (.inl 3),some (.inl 8),some (.inl 13),some (.inl 19),some (.inl 34),
    some (.inl 43),some (.inl 39),some (.inl 14),some (.inl 35),some (.inl 41),
    some (.inl 6),some (.inl 26),some (.inl 20),none,some (.inl 21),
    some (.inl 29),some (.inl 42),some (.inl 15),some (.inl 37),some (.inl 27),
    some (.inl 28),some (.inl 22),some (.inl 12),some (.inl 25),none,
    some (.inl 11),some (.inl 9),some (.inl 0)]

def first : List ℕ :=
  [11,10,24,28,42,18,20,32,36,2,13,16,14,39,46,22,4,41,7,30,
    44,1,9,29,47,21,37,40,6,33,0,26,15,17,43,19,35,12,25]

def last : List ℕ :=
  [47,13,16,20,10,1,30,19,21,46,9,45,42,22,27,37,18,17,4,23,32,
    34,41,15,6,43,31,39,40,35,12,7,8,3,24,28,11,38,5,26,0,29,
    36,25]

def copies : List ℕ :=
  [11,27,34,45,23,23,23,11,11,23,11,11,45,38,38,27,27,11,3,11,
    38,31,11,34,5,11,5,34,34,31,11,11,11,11,11,11,11,11,11,11,
    11,11,11,11]

def handoff : List ℕ :=
  [47,17,43,9,9,9,9,19,21,9,9,45,
    9,23,23,17,17,17,17,23,23,43,41,43,
    43,43,43,43,43,43,12,0,0,0,0,0,
    0,0,0,0,0,0,0,0]

def pairs : List (J × J × Bool) :=
  [(0,0,false),(1,0,true),(2,0,false),(0,0,false),(0,0,false),(0,0,false),
    (0,0,false),(0,0,false),(0,0,false),(0,0,false),(0,0,false),(0,0,false),
    (0,0,false),(1,0,true),(1,0,true),(1,0,true),(1,0,true),(1,0,false),
    (1,0,true),(1,0,false),(1,0,true),(2,0,false),(2,0,false),(2,0,false),
    (2,0,false),(2,0,false),(2,0,false),(2,0,false),(2,0,false),(2,0,false),
    (2,0,false),(0,0,false),(0,0,false),(0,0,false),(0,0,false),(0,0,false),
    (0,0,false),(0,0,false),(0,0,false),(0,0,false),(0,0,false),(0,0,false),
    (0,0,false),(0,0,false)]

def reportA : List I :=
  [0,1,2,3,0,1,2,3,0,1,2,3,0,1,0,1,0,1,2,3,0,1,1,0,
    0,1,2,3,0,1,2,3,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,3,
    0,0,2,3,0,1,2,3,0,1,2,3,0,1,2,0,0,1,2,3,0,1,2,3,
    0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,0,2,2,
    0,1,2,3,0,1,0,1,0,1,2,3,0,1,0,1,0,1,2,3,0,1,2,3,
    0,1,2,3,0,1,1,0,0,1,2,3,0,1,2,0,0,1,1,0,0,1,2,3,
    0,1,2,3,0,1,2,3,0,1,0,1,0,1,2,3,0,1,2,3,0,1,2,3,
    0,1,2,3,0,1,2,3,0,1,2,3,0,0,2,2,0,1,2,0,0,1,2,3]

def reportB : List I :=
  [0,1,0,3,0,1,2,3,0,0,0,0,0,1,2,0,0,1,2,3,0,0,2,3,
    0,1,2,3,0,0,2,3,0,1,0,3,0,1,2,3,0,1,2,3,0,0,2,3,
    0,1,2,3,0,1,2,3,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,3,
    0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,
    0,0,2,3,0,1,0,3,0,1,2,0,0,1,2,3,0,1,0,3,0,0,2,3,
    0,1,2,3,0,1,2,3,0,1,2,3,0,0,0,0,0,1,2,3,0,1,2,3,
    0,1,0,3,0,1,2,3,0,1,2,0,0,1,2,3,0,1,2,3,0,1,2,3,
    0,0,2,3,0,1,2,3,0,0,0,0,0,1,2,3,0,1,2,3,0,1,2,3]

def readOld : List (Loft.Seed 31 17) :=
  [.inl (2,1),.inl (0,1),.inl (0,1),
    .inl (18,1),.inl (2,1),.inl (2,1),
    .inl (0,1),.inl (2,1),.inl (14,1),
    .inl (7,1),.inl (26,1),.inl (28,1),
    .inl (11,1),.inr ⟨39,2,true,19,1,141322177⟩,.inr ⟨30,1,true,16,1,90481573⟩,
    .inr ⟨26,1,true,10,1,79088478⟩,.inr ⟨6,2,false,20,1,52163485⟩]

def readA : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),
    (0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(1,0,0),(1,0,1),(1,0,2),(1,0,3),
    (1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(2,0,0),(2,1,0),(2,1,1),
    (2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(2,3,1),(2,3,2),
    (2,3,3),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),
    (3,2,1),(3,2,2),(3,2,3),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),
    (0,1,2),(0,1,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),
    (1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,2),(2,0,0),(2,0,1),
    (2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),
    (2,3,1),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),
    (3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(0,0,0),(0,0,1),(0,0,2),
    (0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,3,0),(0,3,1),(0,3,2),
    (0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),
    (1,2,0),(1,2,1),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),
    (2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),
    (3,1,0),(3,1,2),(3,2,0),(3,2,1),(3,2,2),(3,3,0),(3,3,1),(3,3,2),(3,3,3)]

def readB : List Reply :=
  [(0,0,0),(0,0,1),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),
    (0,2,2),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),
    (1,3,0),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,3),(2,1,0),(2,1,1),(2,1,2),
    (2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(2,3,2),(2,3,3),(3,0,0),
    (3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,3,0),
    (3,3,1),(3,3,2),(3,3,3),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),
    (0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),
    (0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),
    (2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(3,0,0),(3,0,1),
    (3,0,3),(3,1,0),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),
    (3,3,1),(3,3,2),(3,3,3),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,1),(0,0,2),
    (0,0,3),(0,1,0),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),
    (0,3,3),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(2,0,0),
    (2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,2),
    (2,2,3),(2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,1,0),(3,1,1),(3,1,2),
    (3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3)]

def indexA : List (Fin 48) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,12,13,14,15,16,17,18,19,19,18,
    20,21,22,23,14,15,16,17,24,24,24,24,25,26,27,28,29,30,31,32,33,34,35,36,
    37,37,38,39,40,41,42,43,44,45,46,47,39,37,38,39,0,1,2,3,4,5,6,7,
    4,5,6,7,0,1,2,3,8,9,10,11,12,13,14,15,16,17,18,19,20,20,21,21,
    22,23,24,25,26,27,26,27,28,29,30,31,32,33,32,33,34,35,36,37,38,39,40,41,
    42,43,44,45,46,47,47,46,0,1,2,3,4,5,6,4,7,8,8,7,9,10,11,12,
    13,14,15,16,17,18,19,20,21,22,21,22,23,24,25,26,27,28,29,30,31,32,33,34,
    31,32,33,34,27,28,29,30,35,36,37,38,39,39,40,40,41,42,43,41,44,45,46,47]

def indexB : List (Fin 48) :=
  [0,1,0,2,3,4,5,6,7,7,7,7,7,8,9,7,10,11,12,13,10,10,12,13,
    14,15,16,17,18,18,19,20,21,22,21,23,24,25,26,27,28,29,30,31,32,32,33,34,
    35,36,37,38,39,40,41,42,43,43,43,43,44,45,46,47,0,1,2,3,4,5,6,7,
    8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,20,21,22,23,16,17,18,19,
    24,24,25,26,27,28,27,30,26,24,25,26,27,28,29,30,31,32,31,33,34,34,35,36,
    37,38,39,40,41,42,43,44,0,1,2,3,4,4,4,4,5,6,7,8,9,10,11,12,
    14,13,14,15,16,17,18,19,15,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,
    28,28,29,30,31,32,33,34,35,35,35,35,36,37,38,39,40,41,42,43,44,45,46,47]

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
  [(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(false,false),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(true,false),(false,false),(false,false),(false,true),(false,true),(false,false),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(false,true),(false,false),(false,false),(false,true),(true,false),(true,true)]

def classesB : List Label :=
  [(false,false),(false,true),(true,false),(true,false),(false,false),(false,false),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(false,true),(false,false),
    (false,false),(false,true),(false,false),(false,true),(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true),
    (false,false),(false,true),(false,false),(false,true),(false,false),(false,true),(true,false),(true,true),(false,false),(false,true),(true,false),(true,true)]

def extraA : List (J × ℕ × ℕ × ℕ) :=
  [(0,0,0,0),(0,9,0,11),(0,0,0,0),(0,2,2,11),(0,0,0,0),(0,0,0,0),
    (0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]

def extraB : List (J × ℕ × ℕ × ℕ) :=
  [(2,5,11,6),(1,0,9,3),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),
    (0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)]

def mask : Mask where
  p := frame
  left u i := classesA.getD (4*number u+i.val) (false,false)
  right v i := classesB.getD (4*number v+i.val) (false,false)
  broadA := by decide +kernel
  broadB := by decide +kernel

theorem paths : Spur.Paths mask centers := by
  have a : ∀ (i : J) (b l : I), let t := extraA.getD (number (i,b)) (0,0,0,0);
    Spur.enter mask centers (i,b) l t.1 (site t.2.1) (site t.2.2.1) (site t.2.2.2) := by decide +kernel
  have b : ∀ (j : J) (c l : I), let t := extraB.getD (number (j,c)) (0,0,0,0);
    Spur.exit mask centers (j,c) l t.1 (site t.2.1) (site t.2.2.1) (site t.2.2.2) := by decide +kernel
  exact ⟨fun u i => ⟨_,_,_,_,a u.1 u.2 i⟩,fun v i => ⟨_,_,_,_,b v.1 v.2 i⟩⟩

theorem fits : Beam.Fits centers := by decide +kernel

def p : Plan 39 48 where
  left u := leftList.getD (code u) none
  right v := rightList.getD (code v) none
  x i := atSlot (first.getD i.val 0)
  y j := atSlot (last.getD j.val 0)
  pass i j := atSlot (if i = 0 then copies.getD j.val 0 else first.getD i.val 0)
  mirror _ := atSlot 0

def sheet : Relay 39 48 where
  p := p
  left u i := reportA.getD (4*code u+i.val) 0
  right v i := reportB.getD (4*code v+i.val) 0
  via _ j := atSlot (handoff.getD j.val 0)
  row i j := if i=0 ∧ p.pass i j ≠ p.x i then
    Shard.clip (some (pairs.getD j.val (0,0,false)).1) else id
  col _ j b :=
    let t := pairs.getD j.val (0,0,false)
    if Win.sign b t.2.1 != t.2.2 then 1 else 0

def old (i : Fin 17) := readOld.getD i.val (.inl (0,0))

def pos (x : J) (a : Reply) : ℕ :=
  64*x.val + 16*a.1.val + 4*a.2.1.val + a.2.2.val

def enc : Relay.Code 48 48 where
  a x i := readA.getD (48*x.val+i.val) (0,0,0)
  b y j := readB.getD (48*y.val+j.val) (0,0,0)
  encA x a := indexA.getD (pos x a) 0
  encB y b := indexB.getD (pos y b) 0

theorem layout : Loft.LayoutOK (w:=mask) sheet AukPayload.plan Braid.Frame.table :=
  by decide +kernel

theorem left_ok : Relay.Code.leftOK mask sheet enc := by decide +kernel
theorem right_ok : Relay.Code.rightOK mask sheet enc := by decide +kernel

/-- The explicit three-question game with compressed inner reports. -/
def small := Relay.Code.game mask sheet enc AukPayload.board

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have h := Double.transfer AukPayload.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Relay.Code.co left_ok right_ok v.base.nontrivial v.base.central h

theorem uniform (x y : Square.J) : small.toGame.w x y = 1 :=
  Relay.Code.weight mask sheet enc AukPayload.board x y

#print axioms uniform
#print axioms paths
#print axioms fits
#print axioms centers
#print axioms layout
#print axioms left_ok
#print axioms right_ok
#print axioms wins
end MIPStar.Connes.Phase3Small.Auk

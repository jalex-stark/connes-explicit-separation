import Connes.Phase3Small.Capture
import Connes.Phase3Small.Restore
import Connes.Phase3Small.PearlPayload

/-! Placement and encoding data generated from Pearl.json by emit.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Pearl
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def rows : List J :=
  [0,0,0,0,2,2,1,1,1,2,2,1]

def cols : List J :=
  [1,2,0,2,0,1,2,2,0,1,0,2]

def axesA : List (J × J) :=
  [(0,1),(1,2),(1,1),(0,1),(0,2),(0,1),(1,2),(1,1),(1,1),(0,1),(0,2),(0,1)]

def axesB : List (J × J) :=
  [(0,0),(0,1),(0,1),(1,2),(0,2),(0,1),(2,2),(0,2),(0,2),(0,1),(1,2),(0,1)]

def leftList : List (Option (Fin 38)) :=
  [some 37,some 18,some 12,some 9,some 29,some 0,some 14,some 27,
    some 31,some 1,some 1,some 11,some 30,some 10,none,some 0,
    none,some 13,some 34,some 4,some 15,some 16,some 35,some 25,
    some 28,none,some 36,some 3,some 19,some 33,some 32,some 0,
    some 6,some 26,some 5,some 2,some 23,some 20,some 0,some 0,
    some 17,some 0,some 22,some 21,some 0,some 24,some 7,some 8]

def rightList : List (Option (Fin 41 ⊕ Fin 38)) :=
  [some (.inl 32),some (.inl 30),some (.inl 40),some (.inl 36),some (.inl 14),
    some (.inl 39),some (.inl 24),some (.inl 12),some (.inl 22),some (.inl 31),
    some (.inl 20),none,some (.inl 16),some (.inl 5),some (.inl 0),
    some (.inr 1),some (.inl 17),some (.inl 35),some (.inl 34),some (.inl 1),
    some (.inl 8),some (.inl 9),some (.inl 3),some (.inl 38),some (.inl 26),
    some (.inl 29),some (.inl 33),some (.inl 37),some (.inl 15),some (.inl 21),
    none,some (.inl 27),some (.inl 18),some (.inl 13),some (.inl 7),
    some (.inl 23),some (.inl 10),none,none,some (.inl 19),
    some (.inl 25),some (.inl 2),some (.inl 4),some (.inl 11),some (.inl 6),
    none,none,some (.inl 28)]

def first : List ℕ :=
  [44,9,35,27,19,34,32,46,47,3,13,11,2,17,6,20,21,40,1,28,
    37,43,42,36,45,23,33,7,24,4,12,8,30,29,18,22,26,0]

def last : List ℕ :=
  [14,19,41,22,42,13,44,34,20,21,36,43,7,33,4,28,12,16,32,39,10,
    29,8,35,6,40,24,31,47,25,1,9,0,26,18,17,3,27,23,5,2]

def copies : List ℕ :=
  [39,41,5,44,44,39,38,38,44,39,44,31,41,31,44,31,31,41,41,15,
    44,15,44,15,44,44,44,5,5,44,44,44,44,44,44,44,44,44,44,44,
    44]

def parts : List (Option J) :=
  [none,none,none,none,none,some 2,none,none,none,none,
    some 1,none,none,none,none,some 2,none,none,none,none,
    none,none,none,none,none,none,none,none,none,none,
    none,some 1,none,none,none,none,none,none,some 0,some 0,
    none,some 1,none,none,none,none,none,none]

def linkList : List ℕ :=
  [0,0,0,0,0,6,0,0,0,0,15,0,0,0,0,10,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,4,0,0,0,0,0,0,20,22,0,4,0,0,0,0,0,0]

def flipList : List ℕ :=
  [31,41]

def mirrorList : List ℕ :=
  [10]

def readA : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),
    (0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),
    (1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),
    (1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),
    (2,1,2),(2,1,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),
    (3,1,3),(3,2,0),(3,3,0),(3,3,1),(0,0,0),(0,0,0),(0,1,0),(0,1,1),(0,1,2),
    (0,1,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),
    (1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),
    (1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),
    (2,0,2),(2,0,3),(2,1,0),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(2,3,1),
    (2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),
    (3,1,3),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),
    (1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),
    (1,2,2),(1,3,0),(1,3,2),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),
    (2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),
    (3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),
    (3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3)]

def readB : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(1,0,0),
    (1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),
    (1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),
    (2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),
    (2,3,0),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),
    (3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),(3,3,3),(0,0,0),
    (0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),
    (0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),
    (1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),
    (1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),
    (2,1,1),(2,1,2),(2,1,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),
    (3,1,2),(3,1,3),(3,2,0),(3,3,0),(3,3,1),(3,3,2),(3,3,3),(0,0,0),(0,0,1),
    (0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),
    (0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),
    (1,1,0),(1,2,0),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),
    (2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),
    (2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),
    (3,2,0),(3,3,0),(3,3,1),(3,3,2),(3,3,3),(0,0,0)]

def indexA : List (Fin 50) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,21,20,
    22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,30,31,32,33,34,35,36,37,
    38,39,40,41,42,43,44,45,46,46,46,46,47,48,48,47,0,0,0,0,1,2,3,4,
    5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,
    29,30,31,32,33,33,33,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,
    42,43,44,45,46,47,48,49,0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,7,
    8,9,10,11,12,13,14,15,16,16,17,17,18,18,19,19,20,21,22,23,24,25,24,25,
    26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]

def indexB : List (Fin 53) :=
  [0,1,2,3,0,1,2,3,4,5,6,7,4,5,6,7,8,9,10,11,12,13,14,15,
    16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,36,36,36,
    37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,0,1,2,3,4,5,6,7,
    8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,36,37,38,39,36,37,38,39,32,33,34,35,40,41,42,43,44,45,46,47,
    48,48,48,48,49,50,51,52,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
    16,17,18,19,20,20,20,20,21,21,21,21,22,23,24,25,26,27,28,29,30,31,32,33,
    34,35,36,37,38,39,40,41,42,43,44,45,46,46,46,46,47,47,47,47,48,49,50,51]

def frame : Frame where
  w := ⟨fun u => rows.getD (number u) 0,fun v => cols.getD (number v) 0⟩
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

def p : Plan 38 41 where
  left u := leftList.getD (code u) none
  right v := rightList.getD (code v) none
  x i := atSlot (first.getD i.val 0)
  y j := atSlot (last.getD j.val 0)
  pass i j := atSlot (if i = 1 ∧ j = 1 then 10 else if i = 0 then copies.getD j.val 0 else first.getD i.val 0)
  mirror _ := atSlot 0

def sheet : Shard.Sheet 38 41 where
  p := p
  part u := parts.getD (code u) none
  tag u := atSlot (linkList.getD (code u) 0)
  bit u j := if code u ∈ mirrorList then Shard.clip (parts.getD (code u) none) j
    else if code u ∈ flipList then
      (if Win.sign j 0 then 0 else 1)
    else Shard.clip (some 0) j

def pos (x : J) (a : Reply) : ℕ :=
  64*x.val + 16*a.1.val + 4*a.2.1.val + a.2.2.val

def enc : Code 50 53 where
  a x i := readA.getD (50*x.val+i.val) (0,0,0)
  b y j := readB.getD (53*y.val+j.val) (0,0,0)
  encA x a := indexA.getD (pos x a) 0
  encB y b := indexB.getD (pos y b) 0

theorem layout : Valid sheet frame PearlPayload.board :=
  validate sheet frame PearlPayload.board
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem left_ok : Code.leftOK frame sheet enc := by decide +kernel
theorem right_ok : Code.rightOK frame sheet enc := by decide +kernel

/-- The explicit three-question game with compressed inner reports. -/
def small := Code.game frame sheet enc PearlPayload.board

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have h := Double.transfer PearlPayload.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Code.co left_ok right_ok v.base.nontrivial v.base.central h

#print axioms layout
#print axioms left_ok
#print axioms right_ok
#print axioms wins
end MIPStar.Connes.Phase3Small.Pearl

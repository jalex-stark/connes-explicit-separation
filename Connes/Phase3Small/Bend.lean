import Connes.Phase3Small.Capture
import Connes.Phase3Small.Restore
import Connes.Phase3Small.BendPayload

/-! Placement and encoding data generated from Bend.json by emit.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Bend
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def rows : List J :=
  [0,0,0,0,2,2,1,1,1,2,2,1]

def cols : List J :=
  [2,2,0,2,0,1,1,2,0,1,0,1]

def axesA : List (J × J) :=
  [(0,1),(0,1),(0,1),(1,1),(1,1),(0,1),(1,2),(0,1),(0,1),(1,2),(1,1),(0,1)]

def axesB : List (J × J) :=
  [(0,1),(0,1),(0,1),(1,2),(0,1),(0,1),(2,2),(0,1),(0,1),(0,1),(0,1),(0,2)]

def leftList : List (Option (Fin 40)) :=
  [some 0,some 20,some 19,some 0,some 31,some 9,some 16,some 29,
    some 33,some 1,some 0,some 36,some 34,some 12,some 27,some 32,
    some 15,some 25,some 13,some 0,some 26,some 18,some 7,some 22,
    some 3,some 38,none,none,some 6,some 28,some 0,some 2,
    some 39,some 35,some 5,some 0,some 8,some 17,some 4,some 30,
    some 14,some 37,some 24,some 23,some 0,some 11,some 10,some 21]

def rightList : List (Option (Fin 39 ⊕ Fin 40)) :=
  [some (.inl 8),none,some (.inl 11),some (.inl 30),some (.inl 14),
    none,some (.inl 24),some (.inl 28),some (.inl 22),some (.inl 34),
    some (.inl 20),none,some (.inl 16),some (.inl 26),some (.inl 0),
    some (.inl 37),some (.inl 10),some (.inl 5),some (.inl 4),some (.inl 23),
    some (.inl 33),some (.inl 17),some (.inl 19),some (.inl 2),none,
    some (.inl 31),none,some (.inl 29),some (.inl 15),some (.inl 21),
    none,some (.inl 27),some (.inl 32),some (.inl 13),some (.inl 7),
    some (.inl 9),none,some (.inl 18),some (.inl 3),some (.inl 12),
    some (.inl 25),some (.inl 1),some (.inl 35),none,some (.inl 38),
    some (.inl 6),some (.inl 36),none]

def first : List ℕ :=
  [3,9,31,24,38,34,28,22,36,5,46,45,13,18,40,16,6,37,21,2,
    1,47,23,43,42,17,20,14,29,7,39,4,15,8,12,33,11,41,25,32]

def last : List ℕ :=
  [14,41,23,38,18,17,45,34,0,35,16,2,39,33,4,28,12,21,37,22,10,
    29,8,19,6,40,13,31,7,27,3,25,32,20,9,42,46,15,44]

def copies : List ℕ :=
  [10,35,3,3,3,19,10,3,3,3,0,35,3,0,3,35,35,0,35,3,
    44,30,44,3,44,44,30,30,30,3,3,3,3,3,3,3,3,3,3]

def parts : List (Option J) :=
  [some 1,none,none,none,none,none,none,none,none,none,
    some 0,none,none,none,none,none,none,none,none,some 0,
    none,none,none,none,none,none,none,none,none,none,
    some 2,none,none,none,none,some 1,none,none,none,none,
    none,none,none,none,some 2,none,none,none]

def linkList : List ℕ :=
  [4,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,18,0,0,0,0,
    0,0,0,0,0,0,22,0,0,0,0,39,0,0,0,0,0,0,0,0,22,0,0,0]

def flipList : List ℕ :=
  [0,35]

def mirrorList : List ℕ :=
  []

def readA : List Reply :=
  [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),
    (0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),
    (1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),
    (1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),
    (2,1,2),(2,1,3),(2,2,0),(2,2,2),(2,3,0),(2,3,1),(2,3,2),(2,3,3),(3,0,0),
    (3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(0,0,0),(0,0,1),
    (0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(1,0,0),(1,0,1),(1,0,2),
    (1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),
    (1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),
    (2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,3,0),(3,0,0),(3,0,1),(3,0,2),(3,0,3),
    (3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,3,0),(3,3,1),(3,3,2),
    (3,3,3),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,1),(0,0,2),(0,0,3),
    (0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),
    (0,3,1),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),
    (1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),
    (2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(3,0,0),(3,0,1),
    (3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),
    (3,3,1),(3,3,2),(3,3,3)]

def readB : List Reply :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,2,0),(0,2,1),(0,2,2),(0,2,3),
    (0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(1,1,0),
    (1,2,0),(1,2,1),(1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),
    (2,0,1),(2,0,2),(2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),
    (2,2,2),(2,2,3),(2,3,0),(3,0,0),(3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),
    (3,1,2),(3,1,3),(3,2,0),(3,2,1),(3,2,2),(3,2,3),(3,3,0),(3,3,1),(3,3,2),
    (3,3,3),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),
    (0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),(1,0,0),
    (1,0,1),(1,0,2),(1,0,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),
    (1,2,2),(1,2,3),(1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),
    (2,0,3),(2,1,0),(2,1,1),(2,1,2),(2,1,3),(3,0,0),(3,0,1),(3,0,2),(3,0,3),
    (3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,3,0),(3,3,1),(3,3,2),(3,3,3),
    (0,0,0),(0,0,0),(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),
    (0,1,3),(0,2,0),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,3,3),
    (1,0,0),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,2,2),(1,2,3),
    (1,3,0),(1,3,1),(1,3,2),(1,3,3),(2,0,0),(2,0,1),(2,0,2),(2,0,3),(2,1,0),
    (2,1,1),(2,1,2),(2,1,3),(2,2,0),(2,2,1),(2,2,2),(2,2,3),(2,3,0),(3,0,0),
    (3,0,1),(3,0,2),(3,0,3),(3,1,0),(3,1,1),(3,1,2),(3,1,3),(3,2,0),(3,2,1),
    (3,2,2),(3,2,3),(3,3,0)]

def indexA : List (Fin 52) :=
  [0,1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
    22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,38,39,39,40,41,42,43,
    44,45,46,47,48,49,50,51,44,45,46,47,48,49,50,51,0,1,2,3,4,5,6,7,
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,
    24,25,26,27,28,29,30,31,32,32,32,32,33,33,33,33,34,35,36,37,38,39,40,41,
    42,43,43,42,44,45,46,47,0,1,2,3,4,5,6,7,8,9,10,11,12,13,12,13,
    14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,
    30,31,32,33,34,35,36,37,38,39,39,38,40,41,42,43,44,45,46,47,48,49,50,51]

def indexB : List (Fin 55) :=
  [0,1,2,3,4,4,4,4,5,6,7,8,9,10,11,12,13,14,15,16,17,17,17,17,
    18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,38,38,38,
    39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,0,1,2,3,4,5,6,7,
    8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,36,37,38,39,36,37,38,39,32,33,34,35,40,41,42,43,44,45,46,47,
    48,48,48,48,49,50,51,52,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
    16,16,16,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,
    37,38,39,40,41,41,41,41,42,43,44,45,46,47,48,49,50,51,52,53,54,54,54,54]

def frame : Frame where
  w := ⟨fun u => rows.getD (number u) 0,fun v => cols.getD (number v) 0⟩
  a u := axesA.getD (number u) (0,0)
  b v := axesB.getD (number v) (0,0)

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
  bit u j := if code u ∈ mirrorList then Shard.clip (parts.getD (code u) none) j
    else if code u ∈ flipList then
      (if Win.sign j 0 then 0 else 1)
    else Shard.clip (some 0) j

def pos (x : J) (a : Reply) : ℕ :=
  64*x.val + 16*a.1.val + 4*a.2.1.val + a.2.2.val

def enc : Code 52 55 where
  a x i := readA.getD (52*x.val+i.val) (0,0,0)
  b y j := readB.getD (55*y.val+j.val) (0,0,0)
  encA x a := indexA.getD (pos x a) 0
  encB y b := indexB.getD (pos y b) 0

theorem layout : Valid sheet frame BendPayload.board :=
  validate sheet frame BendPayload.board
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem left_ok : Code.leftOK frame sheet enc := by decide +kernel
theorem right_ok : Code.rightOK frame sheet enc := by decide +kernel

/-- The explicit three-question game with compressed inner reports. -/
def small := Code.game frame sheet enc BendPayload.board

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have h := Double.transfer BendPayload.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Code.co left_ok right_ok v.base.nontrivial v.base.central h

#print axioms layout
#print axioms left_ok
#print axioms right_ok
#print axioms wins
end MIPStar.Connes.Phase3Small.Bend

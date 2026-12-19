import Connes.Phase3Gap.BundleSound
import Connes.Phase3Gap.TightForces
import Connes.Weft.Equal
import Connes.CarryGames

/-! A 6 × 6 game using two layers with 2 active outer outcomes
and at most 7 payload slots at each question. The placement and the
finite checks are self-contained. -/
namespace MIPStar.Connes.Phase3Gap.BraidSix
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Bundle
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

abbrev Q := Fin 6
abbrev L := Fin 12
abbrev A := Fin 31

def colorList : List J := [
  0, 0, 0, 0, 1, 2
]

def centerList : List Q := [
  0, 4, 5
]

def rAList : List J := [
  0, 1, 1, 2, 0, 0, 1, 0, 2, 1,
  2, 2
]

def cBList : List J := [
  0, 1, 2, 2, 1, 1, 2, 2, 1, 1,
  2, 1
]

def repAList : List L := [
  0, 1, 3
]

def repBList : List L := [
  0, 1, 2
]

def xList : List ℕ := [
  0, 28, 20, 7, 26, 31, 24, 21, 27, 37,
  38, 25, 42, 32, 34, 33, 11, 39, 10, 22,
  43, 14, 18, 29, 15, 6, 8, 36, 41, 46,
  9, 17, 16, 5, 45, 12, 2, 44, 40, 19,
  3
]

def yList : List ℕ := [
  0, 1, 9, 6, 16, 39, 46, 15, 30, 31,
  25, 37, 35, 17, 18, 24, 13, 29, 11, 5,
  41, 43, 47, 27, 7, 26, 14, 45, 10, 36,
  40, 44, 19, 8, 32, 22, 2, 33, 3, 21,
  23
]

def copyList : List ℕ := [
  0, 0, 0, 1, 0, 1, 1, 1, 1, 1,
  0, 0, 1, 0, 1, 0, 0, 0, 1, 0,
  0, 1, 1, 1, 1, 1, 1, 0, 1, 0,
  0, 0, 1, 0, 0, 1, 1, 0, 1, 0,
  1
]

def leftList : List (Option (Fin 41)) := [
  some 0, some 0, some 36, some 40, none, some 33, some 25, some 3, some 26, some 30,
  some 18, some 16, some 35, none, some 21, some 24, some 32, some 31, some 22, some 39,
  some 2, some 7, some 19, none, some 6, some 11, some 4, some 8, some 1, some 23,
  none, some 5, some 13, some 15, some 14, none, some 27, some 9, some 10, some 17,
  some 38, some 28, some 12, some 20, some 37, some 34, some 29, none
]

def slotA : List (Site 6) := [
  (0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
  (4, 0), (4, 1), (5, 0), (5, 1)
]

def activeA : List Bool := [
  true, true, false, false,
  true, true, false, false,
  true, true, false, false,
  true, true, false, false,
  true, true, false, false,
  true, true, false, false
]

def numA : List L := [
  0, 1, 0, 0,
  2, 3, 0, 0,
  4, 5, 0, 0,
  6, 7, 0, 0,
  8, 9, 0, 0,
  10, 11, 0, 0
]

def codeA : List (List A) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 20, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 24, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
]

def readA : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (3, 0, 0)]
]

def axisA : Axis 6 12 31 where
  slot i := slotA.getD i.val (0,0)
  active u := activeA.getD (4*u.1.val+u.2.val) false
  number u := numA.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeA.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def rightList : List (Option (Fin 41)) := [
  some 0, some 1, some 36, some 38, none, some 19, some 3, some 24, some 33, some 2,
  some 28, some 18, none, some 16, some 26, some 7, some 4, some 13, some 14, some 32,
  none, some 39, some 35, some 40, some 15, some 10, some 25, some 23, none, some 17,
  some 8, some 9, some 34, some 37, none, some 12, some 29, some 11, none, some 5,
  some 30, some 20, none, some 21, some 31, some 27, some 6, some 22
]

def slotB : List (Site 6) := [
  (0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
  (4, 0), (4, 1), (5, 0), (5, 1)
]

def activeB : List Bool := [
  true, true, false, false,
  true, true, false, false,
  true, true, false, false,
  true, true, false, false,
  true, true, false, false,
  true, true, false, false
]

def numB : List L := [
  0, 1, 0, 0,
  2, 3, 0, 0,
  4, 5, 0, 0,
  6, 7, 0, 0,
  8, 9, 0, 0,
  10, 11, 0, 0
]

def codeB : List (List A) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 21, 21, 21, 22, 23, 24, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
]

def readB : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)]
]

def axisB : Axis 6 12 31 where
  slot i := slotB.getD i.val (0,0)
  active u := activeB.getD (4*u.1.val+u.2.val) false
  number u := numB.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeB.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def firstPath : List (L × L) := [
  (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2),
  (1, 0), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2),
  (0, 0), (0, 1), (0, 2), (0, 0), (0, 1), (0, 2),
  (1, 0), (1, 1), (1, 2), (0, 0), (0, 1), (0, 2),
  (3, 0), (3, 4), (3, 2), (1, 0), (1, 4), (1, 2),
  (3, 0), (3, 4), (3, 2), (3, 0), (3, 4), (3, 2)
]

def lastPath : List (L × L) := [
  (0, 0), (0, 1), (0, 2), (0, 2), (0, 1), (0, 1),
  (0, 2), (0, 2), (0, 1), (0, 1), (0, 2), (0, 1),
  (1, 0), (1, 1), (1, 2), (1, 2), (1, 1), (1, 1),
  (1, 2), (1, 2), (2, 1), (2, 1), (2, 2), (2, 1),
  (3, 0), (3, 1), (3, 2), (3, 2), (3, 1), (3, 1),
  (3, 2), (3, 2), (8, 4), (11, 4), (8, 2), (10, 4)
]

def outer : Grid Q Q where
  r i := colorList.getD i.val 0
  c i := colorList.getD i.val 0
  x i := centerList.getD i.val 0
  y i := centerList.getD i.val 0
  rx := by decide +kernel
  cy := by decide +kernel

def shape : Shape 6 6 12 12 31 31 := ⟨outer,axisA,axisB⟩

def place (k : ℕ) : L × I :=
  (⟨k/4%12,Nat.mod_lt _ (by decide)⟩,⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 12 12 41 41 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA x := repAList.getD x.val 0
  repB y := repBList.getD y.val 0
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right u := rightList.getD (4*u.1.val+u.2.val) none
  x i := place (xList.getD i.val 0)
  y j := place (yList.getD j.val 0)
  pass i j := place (if i.val = 0 then copyList.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

theorem layout : plan.Valid Weft.Equal.board :=
  plan.validate Weft.Equal.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem routed : ∀ i j, j ∈ Weft.Equal.board.choices i → covers plan shape.reach i j := by
  have e : ∀ i, (Weft.Equal.board.choices i).all
      (fun j => decide (covers plan shape.reach i j)) = true := by decide +kernel
  intro i j hj
  exact of_decide_eq_true (List.all_eq_true.mp (e i) j hj)

theorem valid : Valid shape plan Weft.Equal.board 0 where
  layout := layout
  left := by unfold Axis.Safe; decide +kernel
  right := by unfold Axis.Safe; decide +kernel
  paths := Grid.routing (fun x i => firstPath.getD (3*x.val+i.val) (0,0))
    (fun j y => lastPath.getD (12*j.val+y.val) (0,0)) (by decide +kernel) (by decide +kernel)
  center := Or.inl (by decide +kernel)
  checks := routed

def small : CGame := game shape plan Weft.Equal.board

theorem unit_weights (x y : Q) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem at_threshold {i z : ℕ} (f : Weft.Forces Weft.Equal.board z) (h : ¬ Witness (tiny i)) :
    Result small 6 6 31 31 (2*i+2*z+82) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  rw [show 2*i+2*z+82 = bits i z 0 6 by unfold Bundle.bits Bundle.budget; omega]
  exact Bundle.close v.base.nontrivial v.base.central hg (by decide) valid f h

theorem closed : Result small 6 6 31 31 528 :=
  at_threshold (i:=192) (z:=31) (Tight.braid Weft.Equal.valid) Carry.no

#print axioms valid
#print axioms unit_weights
#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.BraidSix

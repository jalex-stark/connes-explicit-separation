import Connes.Phase3Gap.BundleSound
import Connes.Phase3Gap.TightForces
import Connes.Weft.Equal
import Connes.CarryGames

/-! A 5 × 5 game using two layers with 3 active outer outcomes
and at most 9 payload slots at each question. The placement and the
finite checks are self-contained. -/
namespace MIPStar.Connes.Phase3Gap.BraidFive
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Bundle
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

abbrev Q := Fin 5
abbrev L := Fin 15
abbrev A := Fin 40

def colorList : List J := [
  0, 0, 0, 1, 2
]

def centerList : List Q := [
  0, 3, 4
]

def rAList : List J := [
  2, 1, 1, 2, 0, 2, 1, 2, 0, 0,
  1, 1, 0, 2, 2
]

def cBList : List J := [
  2, 2, 2, 0, 1, 1, 1, 0, 0, 0,
  2, 2, 1, 0, 1
]

def repAList : List L := [
  9, 1, 0
]

def repBList : List L := [
  3, 6, 0
]

def xList : List ℕ := [
  25, 5, 41, 1, 3, 31, 2, 4, 24, 30,
  29, 36, 12, 38, 49, 7, 58, 42, 20, 54,
  21, 44, 13, 53, 59, 16, 14, 18, 9, 32,
  15, 17, 28, 6, 45, 39, 55, 52, 40, 57,
  8
]

def yList : List ℕ := [
  27, 12, 25, 50, 2, 33, 32, 46, 3, 13,
  26, 54, 49, 17, 58, 30, 1, 5, 7, 37,
  10, 59, 22, 36, 47, 14, 51, 11, 43, 41,
  28, 0, 29, 57, 42, 4, 18, 21, 39, 31,
  38
]

def copyList : List ℕ := [
  25, 25, 25, 37, 37, 37, 37, 37, 25, 37,
  37, 25, 25, 25, 37, 25, 25, 25, 25, 37,
  37, 37, 37, 25, 37, 25, 25, 37, 25, 25,
  25, 37, 37, 37, 37, 37, 37, 37, 37, 37,
  25
]

def leftList : List (Option (Fin 41)) := [
  none, some 3, some 6, some 4, some 7, some 1, some 33, some 15, some 40, some 28,
  none, none, some 12, some 22, some 26, some 30, some 25, some 31, some 27, none,
  some 18, some 20, none, none, some 8, some 0, none, none, some 32, some 10,
  some 9, some 5, some 29, none, none, none, some 11, some 0, some 13, some 35,
  some 38, some 2, some 17, none, some 21, some 34, none, none, none, some 14,
  none, none, some 37, some 23, some 19, some 36, none, some 39, some 16, some 24
]

def slotA : List (Site 5) := [
  (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1),
  (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2)
]

def activeA : List Bool := [
  true, true, true, false,
  true, true, true, false,
  true, true, true, false,
  true, true, true, false,
  true, true, true, false
]

def numA : List L := [
  0, 1, 2, 0,
  3, 4, 5, 0,
  6, 7, 8, 0,
  9, 10, 11, 0,
  12, 13, 14, 0
]

def codeA : List (List A) := [
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 28, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 28, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 23, 23, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
]

def readA : List (List Label) := [
  [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 3, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 3, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 2, 0), (2, 3, 0), (3, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 3, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]
]

def axisA : Axis 5 15 40 where
  slot i := slotA.getD i.val (0,0)
  active u := activeA.getD (4*u.1.val+u.2.val) false
  number u := numA.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeA.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def rightList : List (Option (Fin 41)) := [
  some 31, some 16, some 4, some 8, some 35, some 17, none, some 18, none, none,
  some 20, some 27, some 1, some 9, some 25, none, none, some 13, some 36, none,
  none, some 37, some 22, none, none, some 2, some 10, some 0, some 30, some 32,
  some 15, some 39, some 6, some 5, none, none, some 23, some 19, some 40, some 38,
  none, some 29, some 34, some 28, none, none, some 7, some 24, none, some 12,
  some 3, some 26, none, none, some 11, none, none, some 33, some 14, some 21
]

def slotB : List (Site 5) := [
  (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1),
  (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2)
]

def activeB : List Bool := [
  true, true, true, false,
  true, true, true, false,
  true, true, true, false,
  true, true, true, false,
  true, true, true, false
]

def numB : List L := [
  0, 1, 2, 0,
  3, 4, 5, 0,
  6, 7, 8, 0,
  9, 10, 11, 0,
  12, 13, 14, 0
]

def codeB : List (List A) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 24, 24, 25, 26, 27, 28, 29, 29, 29, 29, 30, 30, 30, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 22, 22, 22, 23, 23, 23, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 30, 30, 30, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 17, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33]
]

def readB : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (3, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 3, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0)],
  [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]
]

def axisB : Axis 5 15 40 where
  slot i := slotB.getD i.val (0,0)
  active u := activeB.getD (4*u.1.val+u.2.val) false
  number u := numB.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeB.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def firstPath : List (L × L) := [
  (0, 3), (0, 4), (0, 0), (1, 3), (1, 4), (1, 0),
  (6, 9), (1, 14), (6, 10), (0, 3), (0, 4), (0, 0),
  (4, 3), (4, 4), (4, 0), (0, 9), (7, 14), (0, 10),
  (1, 3), (1, 4), (1, 0), (0, 3), (0, 4), (0, 0),
  (9, 8), (4, 14), (9, 2), (4, 3), (4, 6), (4, 0),
  (1, 3), (1, 6), (1, 0), (1, 7), (1, 4), (1, 1),
  (4, 3), (4, 6), (4, 0), (0, 3), (0, 6), (0, 0),
  (0, 7), (0, 4), (0, 1)
]

def lastPath : List (L × L) := [
  (4, 0), (4, 0), (8, 2), (4, 3), (4, 6), (8, 5),
  (4, 6), (4, 3), (8, 8), (8, 8), (8, 2), (4, 0),
  (9, 5), (12, 3), (4, 6), (1, 0), (1, 0), (10, 0),
  (1, 3), (1, 4), (2, 14), (1, 4), (1, 3), (10, 3),
  (6, 3), (6, 0), (1, 0), (6, 4), (6, 3), (1, 4),
  (0, 0), (0, 0), (5, 10), (0, 3), (0, 4), (14, 4),
  (0, 4), (0, 3), (5, 9), (0, 3), (0, 0), (7, 0),
  (0, 4), (0, 3), (7, 4)
]

def outer : Grid Q Q where
  r i := colorList.getD i.val 0
  c i := colorList.getD i.val 0
  x i := centerList.getD i.val 0
  y i := centerList.getD i.val 0
  rx := by decide +kernel
  cy := by decide +kernel

def shape : Shape 5 5 15 15 40 40 := ⟨outer,axisA,axisB⟩

def place (k : ℕ) : L × I :=
  (⟨k/4%15,Nat.mod_lt _ (by decide)⟩,⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 15 15 41 41 where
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
    (fun j y => lastPath.getD (15*j.val+y.val) (0,0)) (by decide +kernel) (by decide +kernel)
  center := Or.inl (by decide +kernel)
  checks := routed

def small : CGame := game shape plan Weft.Equal.board

theorem unit_weights (x y : Q) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem at_threshold {i z : ℕ} (f : Weft.Forces Weft.Equal.board z) (h : ¬ Witness (tiny i)) :
    Result small 5 5 40 40 (2*i+2*z+81) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  rw [show 2*i+2*z+81 = bits i z 0 5 by unfold Bundle.bits Bundle.budget; omega]
  exact Bundle.close v.base.nontrivial v.base.central hg (by decide) valid f h

theorem closed : Result small 5 5 40 40 527 :=
  at_threshold (i:=192) (z:=31) (Tight.braid Weft.Equal.valid) Carry.no

#print axioms valid
#print axioms unit_weights
#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.BraidFive

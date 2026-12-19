import Connes.Phase3Gap.ReefSpur

/-! A 8 by 8 question arrangement of the same conditional payload.
Both levels of the square and each report are checked below. -/
namespace MIPStar.Connes.Phase3Gap.QuayEight
open Square Crown Tradeoff Bundle Bay
open Tradeoff.Single (Plan)
set_option maxHeartbeats 34000000
set_option maxRecDepth 65536

abbrev Q := Fin 8
abbrev L := Fin 16

def colorList : List J := [
  0, 0, 0, 0, 0, 0, 1, 2
]

def centerList : List Q := [
  0, 6, 7
]

def rAList : List J := [
  2, 1, 0, 0, 2, 0, 1, 2, 1, 2,
  0, 2, 1, 0, 0, 2
]

def cBList : List J := [
  0, 1, 0, 0, 2, 1, 2, 2, 2, 0,
  2, 0, 1, 1, 0, 1
]

def repAList : List L := [
  2, 1, 0
]

def repBList : List L := [
  0, 1, 4
]

def xList : List ℕ := [
  32, 0, 42, 16, 24, 13, 56, 40, 4, 51,
  36, 18, 54, 43, 63, 27, 20, 3, 61, 55,
  28, 26, 11, 38, 9, 23, 46, 5, 33, 34,
  49, 48, 60, 29, 2, 14, 19, 8, 41
]

def yList : List ℕ := [
  60, 26, 4, 11, 43, 18, 22, 32, 44, 2,
  56, 42, 24, 40, 36, 58, 0, 19, 20, 16,
  35, 27, 10, 54, 3, 8, 48, 46, 61, 12,
  13, 50, 55, 52, 7, 49, 34, 25, 28, 37
]

def copyList : List ℕ := [
  32, 32, 32, 58, 58, 32, 32, 32, 32, 32,
  32, 32, 32, 32, 32, 32, 32, 58, 32, 32,
  58, 58, 32, 32, 58, 32, 32, 32, 58, 32,
  58, 32, 58, 32, 58, 58, 32, 58, 32, 58
]

def leftList : List (Option (Fin 39)) := [
  some 1, none, some 34, some 17, some 8, some 27, none, none, some 37, some 24,
  none, some 22, none, some 5, some 35, none, some 3, none, some 11, some 36,
  some 16, none, none, some 25, some 4, none, some 21, some 15, some 20, some 33,
  none, none, some 0, some 28, some 29, none, some 10, none, some 23, none,
  some 7, some 38, some 2, some 13, none, none, some 26, none, some 31, some 30,
  none, some 9, none, none, some 12, some 19, some 6, none, some 0, none,
  some 32, some 18, none, some 14
]

def slotA : List (Site 8) := [
  (0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
  (4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0), (7, 1)
]

def activeA : List Bool := [
  true, true, false, false,
  true, true, false, false,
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
  10, 11, 0, 0,
  12, 13, 0, 0,
  14, 15, 0, 0
]

def codeA : List (List (Fin 23)) := [
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 16, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 7, 7, 7, 8, 8, 9, 10, 11, 11, 11, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 13, 16, 16, 16, 16, 17, 17, 17, 17, 18, 19, 18, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 9, 12, 13, 14, 15, 16, 17, 16, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 11, 11, 11, 12, 13, 14, 12, 15, 15, 15, 15, 16, 17, 18, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12, 15, 15, 15, 15, 16, 16, 16, 16, 17, 18, 19, 17, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 7, 7, 7, 8, 9, 10, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 15, 16, 17, 18, 19, 20, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 9, 9, 9, 10, 11, 12, 13, 14, 15, 16, 14, 17, 17, 17, 17, 18, 19, 20, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22]
]

def readA : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 3, 0), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 2, 0), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 2), (2, 0, 0), (3, 0, 0)]
]

def axisA : Axis 8 16 23 where
  slot i := slotA.getD i.val (0,0)
  active u := activeA.getD (4*u.1.val+u.2.val) false
  number u := numA.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeA.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def rightList : List (Option (Fin 40)) := [
  some 16, none, some 9, some 24, some 2, none, none, some 34, some 25, none,
  some 22, some 3, some 29, some 30, none, none, some 19, none, some 5, some 17,
  some 18, none, some 6, none, some 12, some 37, some 1, some 21, some 38, none,
  none, none, some 7, none, some 36, some 20, some 14, some 39, none, none,
  some 13, none, some 11, some 4, some 8, none, some 27, none, some 26, some 35,
  some 31, none, some 33, none, some 23, some 32, some 10, none, some 15, none,
  some 0, some 28, none, none
]

def slotB : List (Site 8) := [
  (0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
  (4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0), (7, 1)
]

def activeB : List Bool := [
  true, true, false, false,
  true, true, false, false,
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
  10, 11, 0, 0,
  12, 13, 0, 0,
  14, 15, 0, 0
]

def codeB : List (List (Fin 23)) := [
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 17, 17, 17, 17, 18, 19, 20, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 13, 15, 16, 16, 17, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 5, 7, 8, 9, 8, 10, 11, 12, 13, 14, 15, 15, 15, 15, 16, 17, 18, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 15, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 16, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 15, 15, 16, 17, 18, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 0, 2, 3, 4, 3, 5, 6, 7, 6, 8, 9, 9, 9, 9, 10, 11, 10, 12, 13, 13, 13, 13, 14, 15, 16, 17, 18, 18, 19, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 9, 9, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21]
]

def readB : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 2), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 2, 0), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 0), (2, 0, 0), (3, 0, 0), (0, 0, 0)]
]

def axisB : Axis 8 16 23 where
  slot i := slotB.getD i.val (0,0)
  active u := activeB.getD (4*u.1.val+u.2.val) false
  number u := numB.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeB.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def firstPath : List (L × L) := [
  (0, 0), (0, 1), (0, 4), (1, 0), (1, 1), (1, 4),
  (2, 0), (2, 1), (2, 4), (2, 0), (2, 1), (2, 4),
  (0, 0), (0, 1), (0, 4), (2, 0), (2, 1), (2, 4),
  (1, 0), (1, 1), (1, 4), (0, 0), (0, 1), (0, 4),
  (1, 0), (1, 1), (1, 4), (0, 0), (0, 1), (0, 4),
  (2, 0), (2, 1), (2, 4), (0, 0), (0, 1), (0, 4),
  (1, 0), (6, 12), (1, 4), (2, 0), (2, 13), (2, 4),
  (2, 0), (2, 12), (2, 4), (0, 0), (0, 13), (0, 4)
]

def lastPath : List (L × L) := [
  (2, 0), (2, 1), (2, 0), (2, 0), (2, 4), (2, 1),
  (2, 4), (2, 4), (2, 4), (2, 0), (2, 4), (2, 0),
  (2, 1), (2, 1), (2, 0), (2, 1), (1, 0), (1, 1),
  (1, 0), (1, 0), (1, 4), (1, 1), (1, 4), (1, 4),
  (1, 4), (1, 0), (1, 4), (1, 0), (6, 1), (6, 1),
  (6, 0), (6, 1), (0, 0), (0, 1), (0, 0), (0, 0),
  (0, 4), (0, 1), (0, 4), (0, 4), (0, 4), (0, 0),
  (0, 4), (0, 0), (0, 1), (0, 1), (0, 0), (0, 1)
]

def outer : Grid Q Q where
  r i := colorList.getD i.val 0
  c i := colorList.getD i.val 0
  x i := centerList.getD i.val 0
  y i := centerList.getD i.val 0
  rx := by decide +kernel
  cy := by decide +kernel

def shape : Shape 8 8 16 16 23 23 := ⟨outer,axisA,axisB⟩

def place (k : ℕ) : L × I :=
  (⟨k/4%16,Nat.mod_lt _ (by decide)⟩,⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 16 16 39 40 where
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

theorem layout : plan.Valid Spur.board :=
  plan.validate Spur.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem routed : ∀ i j, j ∈ Spur.board.choices i → covers plan shape.reach i j := by
  have e : ∀ i, (Spur.board.choices i).all
      (fun j => decide (covers plan shape.reach i j)) = true := by decide +kernel
  intro i j hj
  exact of_decide_eq_true (List.all_eq_true.mp (e i) j hj)

theorem valid : Routed shape plan Spur.board 0 where
  layout := layout
  paths := Grid.routing (fun x i => firstPath.getD (3*x.val+i.val) (0,0))
    (fun j y => lastPath.getD (16*j.val+y.val) (0,0)) (by decide +kernel) (by decide +kernel)
  center := Or.inl (by decide +kernel)
  checks := routed

def small : CGame := game shape plan Spur.board

theorem unit_weights (x y : Q) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem safeA : shape.left.SafeAs (report Spur.rules) plan.left := by
  unfold Axis.SafeAs
  decide +kernel

theorem safeB : shape.right.SafeAs Spur.S' plan.right := by
  unfold Axis.SafeAs Spur.S' Spur.S
  decide +kernel

theorem reduced {i z : ℕ} (f : Point.Forces Spur.board z) (h : ¬ Point.Witness (tiny i)) :
    Result small 8 8 23 23 (2*i+2*z+52) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer SpurBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+52 = Phase3Wing.Twill.Bundle.point_bits i z 0 6 by
    unfold Phase3Wing.Twill.Bundle.point_bits Phase3Wing.Twill.Bundle.point_budget; omega]
  exact Phase3Wing.Twill.Bundle.weak_close Spur.equiv safeA safeB v.base.nontrivial v.base.central
    (Skiff.good _ (Bay.good _ _ (Branch.good _ _ hg))) (by decide) valid f h

#print axioms valid
#print axioms safeA
#print axioms safeB
#print axioms unit_weights
#print axioms reduced
end MIPStar.Connes.Phase3Gap.QuayEight

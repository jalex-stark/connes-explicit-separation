import Connes.Phase3Gap.BundleSound
import Connes.Phase3Gap.TightForces
import Connes.Tradeoff.Saber39x40
import Connes.CarryGames

/-! A 4 × 4 game using two layers with 4 active outer outcomes
and at most 10 payload slots at each question. The placement and the
finite checks are self-contained. -/
namespace MIPStar.Connes.Phase3Gap.Four
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Bundle
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

abbrev Q := Fin 4
abbrev L := Fin 16
abbrev A := Fin 46

def colorList : List J := [
  0, 0, 1, 2
]

def centerList : List Q := [
  0, 2, 3
]

def rAList : List J := [
  0, 2, 0, 1, 1, 2, 1, 0, 1, 2,
  1, 2, 2, 0, 1, 0
]

def cBList : List J := [
  2, 1, 0, 1, 1, 0, 1, 2, 0, 0,
  2, 0, 2, 2, 1, 0
]

def repAList : List L := [
  2, 10, 12
]

def repBList : List L := [
  8, 3, 7
]

def xList : List ℕ := [
  11, 3, 10, 43, 17, 54, 2, 55, 24, 45,
  39, 34, 62, 26, 14, 9, 4, 63, 8, 42,
  19, 47, 58, 33, 52, 31, 32, 40, 23, 49,
  56, 16, 20, 6, 61, 38, 25, 13, 48
]

def yList : List ℕ := [
  35, 39, 38, 6, 55, 63, 58, 51, 1, 26,
  53, 14, 49, 3, 21, 34, 16, 28, 37, 23,
  10, 62, 11, 29, 33, 4, 18, 59, 15, 22,
  40, 60, 13, 61, 43, 31, 32, 2, 41, 27
]

def copyList : List ℕ := [
  11, 11, 11, 18, 18, 11, 11, 18, 18, 11,
  18, 11, 18, 18, 18, 11, 18, 11, 18, 18,
  11, 11, 11, 11, 18, 18, 18, 11, 11, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 11
]

def leftList : List (Option (Fin 39)) := [
  none, none, some 6, some 1, some 16, none, some 33, none, some 18, some 15,
  some 2, some 0, none, some 37, some 14, none, some 31, some 4, some 0, some 20,
  some 32, none, none, some 28, some 8, some 36, some 13, none, none, none,
  none, some 25, some 26, some 23, some 11, none, none, none, some 35, some 10,
  some 27, none, some 19, some 3, none, some 9, none, some 21, some 38, some 29,
  none, none, some 24, none, some 5, some 7, some 30, none, some 22, none,
  none, some 34, some 12, some 17
]

def slotA : List (Site 4) := [
  (0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
  (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)
]

def activeA : List Bool := [
  true, true, true, true,
  true, true, true, true,
  true, true, true, true,
  true, true, true, true
]

def numA : List L := [
  0, 1, 2, 3,
  4, 5, 6, 7,
  8, 9, 10, 11,
  12, 13, 14, 15
]

def codeA : List (List A) := [
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 14, 14, 15, 16, 17, 18, 19, 19, 19, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 36, 36, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 45, 45, 45],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 20, 20, 21, 21, 21, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 38, 38, 38, 39, 39, 39, 39, 40, 40, 40, 40, 41, 41, 41, 41, 42, 43, 44, 45],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 27, 27, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 36, 36, 36, 37, 38, 39, 40, 41, 41, 41, 41, 42, 43, 44, 45],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 11, 12, 13, 14, 14, 14, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 27, 27, 27, 28, 29, 30, 31, 32, 32, 32, 32, 33, 33, 33, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]
]

def readA : List (List Label) := [
  [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (3, 0, 0), (3, 1, 0), (3, 2, 0), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (3, 0, 0), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]
]

def axisA : Axis 4 16 46 where
  slot i := slotA.getD i.val (0,0)
  active u := activeA.getD (4*u.1.val+u.2.val) false
  number u := numA.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeA.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def rightList : List (Option (Fin 40)) := [
  none, some 8, some 37, some 13, some 25, none, some 3, none, none, none,
  some 20, some 22, none, some 32, some 11, some 28, some 16, none, some 26, none,
  none, some 14, some 29, some 19, none, none, some 9, some 39, some 17, some 23,
  none, some 35, some 36, some 24, some 15, some 0, none, some 18, some 2, some 1,
  some 30, some 38, none, some 34, none, none, none, none, none, some 12,
  none, some 7, none, some 10, none, some 4, none, none, some 6, some 27,
  some 31, some 33, some 21, some 5
]

def slotB : List (Site 4) := [
  (0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
  (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)
]

def activeB : List Bool := [
  true, true, true, true,
  true, true, true, true,
  true, true, true, true,
  true, true, true, true
]

def numB : List L := [
  0, 1, 2, 3,
  4, 5, 6, 7,
  8, 9, 10, 11,
  12, 13, 14, 15
]

def codeB : List (List A) := [
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 17, 17, 17, 18, 19, 20, 21, 22, 22, 22, 22, 23, 23, 23, 23, 24, 24, 24, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 33, 33, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 23, 23, 23, 24, 24, 24, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 41, 41, 41, 42, 43, 44, 45],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 37, 37, 37, 38, 39, 40, 41, 42, 42, 42, 42, 43, 43, 43, 43, 44, 44, 44, 44, 45, 45, 45, 45],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 5, 5, 6, 7, 8, 9, 10, 10, 10, 10, 11, 12, 13, 14, 15, 15, 15, 15, 16, 17, 18, 19, 20, 20, 20, 20, 21, 21, 21, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]
]

def readB : List (List Label) := [
  [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 2, 0), (3, 3, 0)],
  [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]
]

def axisB : Axis 4 16 46 where
  slot i := slotB.getD i.val (0,0)
  active u := activeB.getD (4*u.1.val+u.2.val) false
  number u := numB.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeB.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def firstPath : List (L × L) := [
  (0, 5), (13, 4), (7, 12), (12, 11), (11, 1), (12, 0),
  (0, 8), (2, 3), (2, 7), (6, 2), (3, 3), (3, 7),
  (4, 5), (10, 1), (3, 12), (12, 11), (11, 1), (12, 0),
  (4, 8), (3, 3), (3, 7), (2, 2), (2, 3), (2, 7),
  (4, 8), (3, 6), (3, 10), (12, 11), (12, 4), (12, 0),
  (4, 5), (3, 3), (3, 7), (12, 11), (11, 1), (11, 7),
  (12, 8), (11, 3), (11, 7), (0, 9), (2, 3), (2, 7),
  (4, 5), (3, 6), (3, 12), (0, 5), (2, 6), (7, 10)
]

def lastPath : List (L × L) := [
  (13, 7), (15, 6), (2, 2), (2, 3), (13, 3), (0, 8),
  (2, 3), (2, 7), (0, 8), (0, 8), (7, 7), (7, 2),
  (7, 7), (7, 7), (2, 3), (2, 2), (4, 13), (4, 1),
  (6, 8), (3, 3), (4, 1), (4, 5), (3, 3), (3, 7),
  (4, 5), (4, 5), (3, 7), (14, 5), (3, 7), (3, 7),
  (6, 3), (6, 8), (1, 0), (1, 4), (9, 11), (11, 3),
  (1, 4), (1, 11), (9, 4), (11, 7), (12, 8), (9, 11),
  (1, 0), (1, 11), (11, 7), (9, 0), (1, 4), (1, 11)
]

def outer : Grid Q Q where
  r i := colorList.getD i.val 0
  c i := colorList.getD i.val 0
  x i := centerList.getD i.val 0
  y i := centerList.getD i.val 0
  rx := by decide +kernel
  cy := by decide +kernel

def shape : Shape 4 4 16 16 46 46 := ⟨outer,axisA,axisB⟩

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

theorem layout : plan.Valid Saber39x40.board :=
  plan.validate Saber39x40.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem routed : ∀ i j, j ∈ Saber39x40.board.choices i → covers plan shape.reach i j := by
  have e : ∀ i, (Saber39x40.board.choices i).all
      (fun j => decide (covers plan shape.reach i j)) = true := by decide +kernel
  intro i j hj
  exact of_decide_eq_true (List.all_eq_true.mp (e i) j hj)

theorem valid : Valid shape plan Saber39x40.board 0 where
  layout := layout
  left := by unfold Axis.Safe; decide +kernel
  right := by unfold Axis.Safe; decide +kernel
  paths := Grid.routing (fun x i => firstPath.getD (3*x.val+i.val) (0,0))
    (fun j y => lastPath.getD (16*j.val+y.val) (0,0)) (by decide +kernel) (by decide +kernel)
  center := Or.inl (by decide +kernel)
  checks := routed

def small : CGame := game shape plan Saber39x40.board

theorem unit_weights (x y : Q) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem at_threshold {i z : ℕ} (f : Weft.Forces Saber39x40.board z) (h : ¬ Witness (tiny i)) :
    Result small 4 4 46 46 (2*i+2*z+80) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+80 = bits i z 0 4 by unfold Bundle.bits Bundle.budget; omega]
  exact Bundle.close v.base.nontrivial v.base.central hg (by decide) valid f h

theorem closed : Result small 4 4 46 46 576 :=
  at_threshold (i:=192) (z:=56) (Tight.saber Saber39x40.valid) Carry.no

#print axioms valid
#print axioms unit_weights
#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.Four

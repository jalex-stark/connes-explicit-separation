import Connes.Phase3Gap.ReefSpur

/-! A 5 by 5 question arrangement of the same conditional payload.
Both levels of the square and each report are checked below. -/
namespace MIPStar.Connes.Phase3Gap.QuayFive
open Square Crown Tradeoff Bundle Bay
open Tradeoff.Single (Plan)
set_option maxHeartbeats 34000000
set_option maxRecDepth 65536

abbrev Q := Fin 5
abbrev L := Fin 10

def colorList : List J := [
  0, 0, 0, 1, 2
]

def centerList : List Q := [
  0, 3, 4
]

def rAList : List J := [
  0, 0, 1, 0, 2, 1, 1, 1, 0, 2
]

def cBList : List J := [
  0, 2, 1, 1, 2, 1, 2, 1, 2, 1
]

def repAList : List L := [
  0, 2, 4
]

def repBList : List L := [
  0, 2, 4
]

def xList : List ℕ := [
  0, 4, 12, 29, 22, 11, 37, 30, 3, 10,
  26, 20, 31, 15, 7, 23, 28, 19, 9, 36,
  33, 25, 5, 14, 18, 13, 21, 38, 35, 16,
  27, 8, 24, 32, 2, 39, 6, 17, 34
]

def yList : List ℕ := [
  0, 1, 17, 33, 29, 26, 25, 7, 36, 15,
  37, 4, 19, 8, 39, 18, 10, 31, 27, 28,
  9, 16, 14, 23, 11, 32, 34, 6, 13, 24,
  38, 20, 2, 5, 21, 35, 3, 30, 22, 12
]

def copyList : List ℕ := [
  0, 0, 0, 0, 0, 1, 0, 1, 0, 1,
  0, 0, 1, 0, 1, 1, 1, 1, 1, 0,
  0, 0, 1, 1, 1, 0, 1, 1, 0, 0,
  1, 0, 1, 0, 0, 1, 1, 1, 1, 0
]

def leftList : List (Option (Fin 39)) := [
  some 0, some 0, some 34, some 8, some 1, some 22, some 36, some 14, some 31, some 18,
  some 9, some 5, some 2, some 25, some 23, some 13, some 29, some 37, some 24, some 17,
  some 11, some 26, some 4, some 15, some 32, some 21, some 10, some 30, some 16, some 3,
  some 7, some 12, some 33, some 20, some 38, some 28, some 19, some 6, some 27, some 35
]

def slotA : List (Site 5) := [
  (0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
  (4, 0), (4, 1)
]

def activeA : List Bool := [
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
  8, 9, 0, 0
]

def codeA : List (List (Fin 31)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 26, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 19, 21, 22, 23, 24, 25, 26, 27, 28, 26, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 19, 22, 23, 24, 25, 26, 27, 28, 26, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 11, 12, 13, 11, 14, 15, 16, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 11, 13, 14, 15, 16, 14, 17, 18, 19, 20, 21, 22, 23, 21, 24, 25, 26, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29]
]

def readA : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0), (0, 0, 0)]
]

def axisA : Axis 5 10 31 where
  slot i := slotA.getD i.val (0,0)
  active u := activeA.getD (4*u.1.val+u.2.val) false
  number u := numA.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeA.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def rightList : List (Option (Fin 40)) := [
  some 0, some 1, some 32, some 36, some 11, some 33, some 27, some 7, some 13, some 20,
  some 16, some 24, some 39, some 28, some 22, some 9, some 21, some 2, some 15, some 12,
  some 31, some 34, some 38, some 23, some 29, some 6, some 5, some 18, some 19, some 4,
  some 37, some 17, some 25, some 3, some 26, some 35, some 8, some 10, some 30, some 14
]

def slotB : List (Site 5) := [
  (0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
  (4, 0), (4, 1)
]

def activeB : List Bool := [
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
  8, 9, 0, 0
]

def codeB : List (List (Fin 31)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 11, 13, 14, 15, 14, 16, 17, 18, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 26, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 16, 18, 19, 20, 21, 19, 22, 23, 22, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 24, 25, 26, 25, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 10, 11, 12, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30]
]

def readB : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (3, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (3, 0, 0)]
]

def axisB : Axis 5 10 31 where
  slot i := slotB.getD i.val (0,0)
  active u := activeB.getD (4*u.1.val+u.2.val) false
  number u := numB.getD (4*u.1.val+u.2.val) 0
  encode i u := (codeB.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0,0)
  active_slot := by decide +kernel
  number_slot := by decide +kernel

def firstPath : List (L × L) := [
  (0, 0), (0, 2), (0, 1), (0, 0), (0, 2), (0, 1),
  (2, 0), (2, 2), (2, 1), (0, 0), (0, 2), (0, 1),
  (4, 0), (4, 2), (4, 1), (2, 0), (2, 2), (2, 1),
  (2, 0), (2, 2), (2, 4), (2, 0), (2, 2), (2, 4),
  (0, 0), (0, 2), (0, 4), (4, 0), (4, 2), (4, 4)
]

def lastPath : List (L × L) := [
  (0, 0), (0, 1), (0, 2), (0, 2), (0, 1), (0, 2),
  (0, 1), (0, 2), (0, 1), (0, 2), (2, 0), (2, 1),
  (2, 2), (2, 2), (2, 1), (2, 2), (2, 1), (2, 2),
  (2, 1), (2, 2), (4, 0), (4, 1), (4, 2), (4, 2),
  (4, 1), (4, 2), (4, 1), (4, 2), (4, 1), (4, 2)
]

def outer : Grid Q Q where
  r i := colorList.getD i.val 0
  c i := colorList.getD i.val 0
  x i := centerList.getD i.val 0
  y i := centerList.getD i.val 0
  rx := by decide +kernel
  cy := by decide +kernel

def shape : Shape 5 5 10 10 31 31 := ⟨outer,axisA,axisB⟩

def place (k : ℕ) : L × I :=
  (⟨k/4%10,Nat.mod_lt _ (by decide)⟩,⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 10 10 39 40 where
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
    (fun j y => lastPath.getD (10*j.val+y.val) (0,0)) (by decide +kernel) (by decide +kernel)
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
    Result small 5 5 31 31 (2*i+2*z+51) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer SpurBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+51 = Phase3Wing.Twill.Bundle.point_bits i z 0 5 by
    unfold Phase3Wing.Twill.Bundle.point_bits Phase3Wing.Twill.Bundle.point_budget; omega]
  exact Phase3Wing.Twill.Bundle.weak_close Spur.equiv safeA safeB v.base.nontrivial v.base.central
    (Skiff.good _ (Bay.good _ _ (Branch.good _ _ hg))) (by decide) valid f h

#print axioms valid
#print axioms safeA
#print axioms safeB
#print axioms unit_weights
#print axioms reduced
end MIPStar.Connes.Phase3Gap.QuayFive

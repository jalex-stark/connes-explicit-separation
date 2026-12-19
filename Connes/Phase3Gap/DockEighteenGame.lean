import Connes.Phase3Gap.ReefSpur
import Connes.Phase3Gap.ReachSlim

/-! A single square on 18 questions using conditional recovery on both sides. -/
namespace MIPStar.Connes.Phase3Gap.DockEighteen
open Square Crown Tradeoff Slim
open Tradeoff.Single (Reply Plan)
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def leftList : List (Option (Fin 39)) := [
  some 0, some 0, none, none, none, some 2, some 4, none, some 11, none,
  none, some 5, none, some 10, some 38, none, none, none, some 20, some 12,
  some 30, some 13, none, some 28, some 32, some 35, none, none, some 6, none,
  some 7, none, none, none, some 36, some 14, some 29, none, some 33, none,
  none, some 3, some 21, none, some 19, some 25, some 24, none, none, some 1,
  some 37, none, some 16, some 26, none, some 15, some 18, some 34, some 22, none,
  some 23, some 31, none, none, some 27, none, some 9, none, none, none,
  some 8, some 17
]

def codeA : List (List (Fin 10)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 7, 8, 9],
  [0, 0, 0, 0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [0, 1, 2, 0, 3, 4, 5, 3, 6, 6, 6, 6, 7, 8, 7, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 9, 9, 9],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 6],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 5, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9],
  [0, 1, 2, 0, 3, 4, 3, 5, 6, 7, 8, 6, 9, 9, 9, 9],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9],
  [0, 1, 2, 0, 3, 4, 5, 3, 6, 6, 6, 6, 7, 8, 9, 7],
  [0, 1, 2, 0, 3, 4, 5, 3, 6, 6, 7, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 2, 0, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9]
]

def readA : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (0, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0), (0, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (0, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
]

def axisA : Codec 18 10 where
  encode i u := (codeA.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0)

def rightList : List (Option (Fin 40)) := [
  some 16, some 18, none, none, some 29, none, some 26, some 38, some 17, none,
  none, some 24, some 35, some 34, none, some 9, some 21, some 6, none, none,
  some 8, some 27, none, none, some 37, none, some 39, some 31, some 7, some 4,
  none, none, some 11, none, some 33, some 32, some 13, none, none, some 23,
  some 3, none, none, some 14, some 25, some 20, none, none, some 0, some 1,
  none, none, some 19, none, some 22, none, some 5, none, none, some 12,
  none, some 30, none, some 36, some 10, some 28, none, none, none, none,
  some 15, some 2
]

def codeB : List (List (Fin 10)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 4, 6, 7, 8, 7, 9],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 7, 8],
  [0, 1, 0, 2, 3, 4, 5, 3, 6, 6, 6, 6, 7, 8, 7, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 0, 1, 2, 3, 3, 3, 3, 4, 5, 4, 6, 7, 8, 7, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 4, 6, 7, 7, 8, 9],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 7, 8],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 7, 8, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 9, 9, 9],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 7, 8],
  [0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 6, 5, 7],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9]
]

def readB : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (1, 0), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 3), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
]

def axisB : Codec 18 10 where
  encode i u := (codeB.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0)

def rAList : List J := [
  0, 0, 1, 0, 2, 1, 1, 1, 0, 2,
  1, 2, 0, 1, 2, 0, 1, 2
]

def cBList : List J := [
  0, 2, 1, 1, 2, 1, 2, 1, 2, 1,
  1, 2, 0, 1, 2, 0, 1, 2
]

def xList : List ℕ := [
  0, 49, 5, 41, 6, 11, 28, 30, 70, 66,
  13, 8, 19, 21, 35, 55, 52, 71, 56, 44,
  18, 42, 58, 60, 46, 45, 53, 64, 23, 36,
  20, 61, 24, 38, 57, 25, 34, 50, 14
]

def yList : List ℕ := [
  48, 49, 71, 40, 29, 56, 17, 28, 20, 15,
  64, 32, 59, 36, 43, 70, 0, 8, 1, 52,
  45, 16, 54, 39, 11, 44, 6, 21, 65, 4,
  61, 27, 35, 34, 13, 12, 63, 24, 7, 26
]

def copyList : List ℕ := [
  0, 0, 1, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 1, 0, 1, 1, 0, 0, 0, 0,
  0, 0, 1, 1, 1, 0, 1, 0, 0, 0,
  0, 1, 1, 1, 0, 0, 1, 0, 1, 1
]

def place (k : ℕ) : Fin 18 × I :=
  (⟨k/4%18,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def scheme : Plan 18 18 39 40 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 2, 4 ].getD i.val 0
  repB j := [ 0, 2, 1 ].getD j.val 0
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right v := rightList.getD (4*v.1.val+v.2.val) none
  x i := place (xList.getD i.val 0)
  y j := place (yList.getD j.val 0)
  pass i j := place (if i.val = 0 then copyList.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

def cover : Shape 18 18 10 10 := ⟨axisA,axisB⟩

theorem layout : scheme.Valid Spur.board :=
  scheme.validate Spur.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem safeA : cover.left.SafeAs (Bay.report Spur.rules) scheme.left := by
  unfold Codec.SafeAs
  decide +kernel

theorem safeB : cover.right.SafeAs Spur.S' scheme.right := by
  unfold Codec.SafeAs Spur.S' Spur.S
  decide +kernel

def small : CGame := game cover scheme Spur.board

theorem unit_weights (x y : Fin 18) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem reduced {i z : ℕ} (f : Point.Forces Spur.board z) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 18 18 10 10 (2*i+2*z+37) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer SpurBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+37 = Phase3Wing.Twill.Slim.point_loss i z 9 by
    unfold Phase3Wing.Twill.Slim.point_loss Phase3Wing.Twill.Slim.point_price; omega]
  exact Slim.reach_close Spur.equiv v.base.nontrivial v.base.central
    (Skiff.good _ (Bay.good _ _ (Branch.good _ _ hg))) (by decide) layout safeA safeB f h

#print axioms layout
#print axioms safeA
#print axioms safeB
#print axioms unit_weights
#print axioms reduced
end MIPStar.Connes.Phase3Gap.DockEighteen

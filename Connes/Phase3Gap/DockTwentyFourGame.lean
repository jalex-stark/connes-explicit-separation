import Connes.Phase3Gap.ReefSpur
import Connes.Phase3Gap.ReachSlim

/-! A single square on 24 questions using conditional recovery on both sides. -/
namespace MIPStar.Connes.Phase3Gap.DockTwentyFour
open Square Crown Tradeoff Slim
open Tradeoff.Single (Reply Plan)
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def leftList : List (Option (Fin 39)) := [
  some 14, some 2, none, none, some 0, some 19, none, none, none, some 1,
  some 16, none, some 11, none, some 34, none, some 18, some 38, none, none,
  none, some 30, some 36, none, none, none, some 37, none, some 4, none,
  some 26, none, some 28, none, none, some 35, some 23, none, none, none,
  some 3, none, none, none, none, some 0, none, none, some 24, none,
  some 8, none, none, some 32, none, some 22, none, none, none, some 31,
  some 29, none, none, none, some 20, none, none, none, some 12, some 33,
  none, none, none, some 10, none, some 7, none, none, none, some 17,
  some 25, some 6, none, none, none, some 5, some 15, none, some 13, some 21,
  none, none, some 27, some 9, none, none
]

def codeA : List (List (Fin 9)) := [
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 7, 7, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 5, 8, 8, 8, 8],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 5, 8, 8, 8, 8],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 6, 6, 6],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 5, 8, 8, 8, 8],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 7, 8],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 1, 2, 0, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 5, 5, 6, 6, 7, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 5, 6],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 7, 7, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 2, 3, 1, 4, 4, 4, 4, 5, 6, 7, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 5, 6],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 5, 8, 8, 8, 8],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8]
]

def readA : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 2), (3, 3)],
  [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)]
]

def axisA : Codec 24 9 where
  encode i u := (codeA.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0)

def rightList : List (Option (Fin 40)) := [
  some 0, none, none, some 29, some 31, none, some 16, none, none, none,
  some 32, some 35, some 13, none, some 6, none, some 11, some 25, none, none,
  some 34, some 22, none, none, some 18, none, some 36, none, none, none,
  some 20, none, some 17, none, none, some 19, some 1, none, none, none,
  some 28, none, none, none, none, some 30, some 4, none, some 5, none,
  some 24, none, some 9, none, some 7, none, some 39, none, some 14, none,
  some 21, none, none, none, some 38, none, some 2, none, some 15, none,
  none, none, none, none, some 27, none, none, none, none, some 12,
  some 23, none, none, none, some 33, none, some 8, none, none, none,
  some 26, some 10, some 37, none, none, some 3
]

def codeB : List (List (Fin 9)) := [
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 7, 6, 8],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 4, 5, 6, 5, 7],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 5, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 6, 6, 6],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 7, 8],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 6, 6, 6],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 5, 6],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 6, 7, 8, 8, 8, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 2, 4, 5, 6, 7, 8],
  [0, 0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 7, 8]
]

def readB : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3)]
]

def axisB : Codec 24 9 where
  encode i u := (codeB.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0)

def rAList : List J := [
  0, 1, 2, 0, 1, 2, 2, 1, 2, 1,
  1, 1, 1, 2, 0, 1, 1, 1, 0, 0,
  2, 2, 1, 0
]

def cBList : List J := [
  0, 1, 2, 0, 1, 2, 0, 1, 2, 0,
  1, 2, 0, 1, 2, 0, 1, 2, 0, 1,
  2, 0, 1, 2
]

def xList : List ℕ := [
  4, 9, 1, 40, 28, 85, 81, 75, 50, 93,
  73, 12, 68, 88, 0, 86, 10, 79, 16, 5,
  64, 89, 55, 36, 48, 80, 30, 92, 32, 60,
  21, 59, 53, 69, 14, 35, 22, 26, 17
]

def yList : List ℕ := [
  0, 36, 66, 95, 46, 48, 14, 54, 86, 52,
  91, 16, 79, 12, 58, 68, 6, 32, 24, 35,
  30, 60, 21, 80, 50, 17, 90, 74, 40, 3,
  45, 4, 10, 84, 20, 11, 26, 92, 64, 56
]

def copyList : List ℕ := [
  4, 4, 4, 45, 4, 4, 4, 4, 4, 4,
  45, 4, 45, 4, 4, 4, 4, 4, 4, 45,
  4, 4, 45, 4, 4, 45, 4, 4, 4, 45,
  45, 4, 4, 4, 4, 45, 4, 4, 4, 4
]

def place (k : ℕ) : Fin 24 × I :=
  (⟨k/4%24,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def scheme : Plan 24 24 39 40 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 1, 2 ].getD i.val 0
  repB j := [ 0, 1, 2 ].getD j.val 0
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right v := rightList.getD (4*v.1.val+v.2.val) none
  x i := place (xList.getD i.val 0)
  y j := place (yList.getD j.val 0)
  pass i j := place (if i.val = 0 then copyList.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

def cover : Shape 24 24 9 9 := ⟨axisA,axisB⟩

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

theorem unit_weights (x y : Fin 24) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem reduced {i z : ℕ} (f : Point.Forces Spur.board z) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 24 24 9 9 (2*i+2*z+38) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer SpurBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+38 = Phase3Wing.Twill.Slim.point_loss i z 10 by
    unfold Phase3Wing.Twill.Slim.point_loss Phase3Wing.Twill.Slim.point_price; omega]
  exact Slim.reach_close Spur.equiv v.base.nontrivial v.base.central
    (Skiff.good _ (Bay.good _ _ (Branch.good _ _ hg))) (by decide) layout safeA safeB f h

#print axioms layout
#print axioms safeA
#print axioms safeB
#print axioms unit_weights
#print axioms reduced
end MIPStar.Connes.Phase3Gap.DockTwentyFour

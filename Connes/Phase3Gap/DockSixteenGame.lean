import Connes.Phase3Gap.ReefSpur
import Connes.Phase3Gap.ReachSlim

/-! A single square on 16 questions using conditional recovery on both sides. -/
namespace MIPStar.Connes.Phase3Gap.DockSixteen
open Square Crown Tradeoff Slim
open Tradeoff.Single (Reply Plan)
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def leftList : List (Option (Fin 39)) := [
  some 0, some 0, none, none, some 1, some 26, none, some 14, none, none,
  some 4, some 35, some 2, some 25, none, some 13, some 19, some 37, some 28, none,
  some 16, none, some 9, some 15, none, some 18, some 10, some 12, some 33, none,
  some 7, some 27, none, some 20, some 23, none, some 29, none, some 8, none,
  some 11, some 21, none, none, none, some 34, some 24, some 17, some 36, some 3,
  none, none, some 32, none, none, some 5, none, some 6, none, some 31,
  some 30, some 22, some 38, none
]

def codeA : List (List (Fin 11)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 7, 7, 7, 8, 9, 10, 8],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 7, 7, 7, 8, 9, 10, 8],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 7, 9, 10, 10, 10, 10],
  [0, 1, 2, 0, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 8],
  [0, 0, 0, 0, 1, 2, 3, 1, 4, 5, 6, 4, 7, 8, 9, 10],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 8],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 0, 0, 0, 1, 2, 3, 1, 4, 5, 6, 4, 7, 8, 9, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 7, 8, 9],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 5, 5, 6, 7, 8, 9],
  [0, 1, 2, 0, 3, 3, 4, 5, 6, 7, 8, 9, 10, 10, 10, 10]
]

def readA : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (0, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)]
]

def axisA : Codec 16 11 where
  encode i u := (codeA.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0)

def rightList : List (Option (Fin 40)) := [
  some 0, some 32, none, some 36, some 21, some 3, none, none, none, none,
  some 16, some 24, some 13, some 15, some 38, none, some 11, none, some 26, some 10,
  some 19, some 27, none, none, none, some 6, none, some 12, some 8, none,
  some 35, some 9, some 5, some 31, some 20, none, some 39, none, some 30, some 23,
  some 29, some 4, none, some 17, some 25, none, none, some 18, none, some 2,
  none, some 34, none, none, some 22, some 14, some 28, none, none, some 7,
  some 37, some 1, none, some 33
]

def codeB : List (List (Fin 11)) := [
  [0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 7, 7, 8, 9, 8, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 7, 9, 10, 10, 10, 10],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 5, 4, 6, 7, 8, 9, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 5, 5, 6, 7, 8, 9],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 5, 7, 8, 9, 8, 10],
  [0, 1, 0, 2, 3, 4, 3, 5, 6, 7, 8, 9, 10, 10, 10, 10],
  [0, 1, 0, 2, 3, 3, 3, 3, 4, 4, 5, 6, 7, 8, 9, 10],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 9, 8, 10],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 7, 8, 9],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 5, 5, 6, 7, 8, 6],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 7, 8, 9],
  [0, 0, 1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 9, 8, 10]
]

def readB : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (0, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (0, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (0, 0), (0, 0)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 3)]
]

def axisB : Codec 16 11 where
  encode i u := (codeB.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0)

def rAList : List J := [
  0, 0, 1, 0, 2, 1, 1, 1, 0, 2,
  1, 2, 0, 1, 2, 0
]

def cBList : List J := [
  0, 2, 1, 1, 2, 1, 2, 1, 2, 1,
  1, 2, 0, 1, 2, 0
]

def xList : List ℕ := [
  0, 4, 12, 49, 10, 55, 57, 30, 38, 22,
  26, 40, 27, 15, 7, 23, 20, 47, 25, 16,
  33, 41, 61, 34, 46, 13, 5, 31, 18, 36,
  60, 59, 52, 28, 45, 11, 48, 17, 62
]

def yList : List ℕ := [
  0, 61, 49, 5, 41, 32, 25, 59, 28, 31,
  19, 16, 27, 12, 55, 13, 10, 43, 47, 20,
  34, 4, 54, 39, 11, 44, 18, 21, 56, 40,
  38, 33, 1, 63, 51, 30, 3, 60, 14, 36
]

def copyList : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
  1, 0, 1, 0, 1, 0, 1, 1, 1, 0,
  1, 0, 1, 1, 1, 0, 1, 0, 0, 0,
  1, 0, 0, 1, 1, 1, 1, 0, 1, 0
]

def place (k : ℕ) : Fin 16 × I :=
  (⟨k/4%16,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def scheme : Plan 16 16 39 40 where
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

def cover : Shape 16 16 11 11 := ⟨axisA,axisB⟩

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

theorem unit_weights (x y : Fin 16) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem reduced {i z : ℕ} (f : Point.Forces Spur.board z) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 16 16 11 11 (2*i+2*z+36) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer SpurBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+36 = Phase3Wing.Twill.Slim.point_loss i z 8 by
    unfold Phase3Wing.Twill.Slim.point_loss Phase3Wing.Twill.Slim.point_price; omega]
  exact Slim.reach_close Spur.equiv v.base.nontrivial v.base.central
    (Skiff.good _ (Bay.good _ _ (Branch.good _ _ hg))) (by decide) layout safeA safeB f h

#print axioms layout
#print axioms safeA
#print axioms safeB
#print axioms unit_weights
#print axioms reduced
end MIPStar.Connes.Phase3Gap.DockSixteen

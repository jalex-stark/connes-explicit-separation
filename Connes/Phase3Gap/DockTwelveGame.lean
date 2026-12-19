import Connes.Phase3Gap.ReefSpur
import Connes.Phase3Gap.ReachSlim

/-! A single square on 12 questions using conditional recovery on both sides. -/
namespace MIPStar.Connes.Phase3Gap.DockTwelve
open Square Crown Tradeoff Slim
open Tradeoff.Single (Reply Plan)
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def leftList : List (Option (Fin 39)) := [
  some 0, some 0, some 38, none, some 2, some 25, some 34, some 28, some 32, some 15,
  some 10, some 27, some 1, some 20, some 23, none, some 29, none, some 33, some 8,
  none, some 21, some 7, some 5, some 11, none, some 4, some 30, some 31, some 3,
  none, some 12, none, some 17, some 36, some 18, some 24, some 6, some 22, some 26,
  some 16, some 13, some 9, some 14, some 19, some 37, none, some 35
]

def codeA : List (List (Fin 13)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 12],
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 7, 10, 11, 10, 12],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 7, 10, 11, 12, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 12],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 5, 7, 8, 9, 10, 11],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 10, 11, 12],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 9],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 12, 10],
  [0, 1, 2, 0, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 10],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 7, 7, 7, 8, 9, 10, 11]
]

def readA : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)]
]

def axisA : Codec 12 13 where
  encode i u := (codeA.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0)

def rightList : List (Option (Fin 40)) := [
  some 0, some 1, none, some 35, some 25, some 33, some 5, some 30, some 31, some 20,
  none, some 6, some 39, some 28, some 37, some 17, none, some 9, some 15, some 27,
  some 13, some 34, some 29, some 23, none, some 2, some 4, some 18, some 19, none,
  some 12, some 14, none, some 3, some 22, some 36, some 8, some 10, some 16, none,
  some 26, some 11, some 38, some 24, some 21, some 32, none, some 7
]

def codeB : List (List (Fin 13)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 10, 9, 11],
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 7, 9, 10, 10, 11, 12],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 9, 10, 11],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 10, 12],
  [0, 0, 0, 0, 1, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 0, 2, 3, 4, 5, 3, 6, 7, 6, 8, 9, 10, 11, 12],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 12],
  [0, 1, 0, 2, 3, 4, 3, 5, 6, 7, 6, 8, 9, 10, 11, 12],
  [0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 7, 7, 8, 9, 10, 11]
]

def readB : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)]
]

def axisB : Codec 12 13 where
  encode i u := (codeB.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0)

def rAList : List J := [
  0, 0, 1, 0, 2, 1, 1, 1, 0, 2,
  1, 2
]

def cBList : List J := [
  0, 2, 1, 1, 2, 1, 2, 1, 2, 1,
  1, 2
]

def xList : List ℕ := [
  0, 12, 4, 29, 26, 23, 37, 22, 19, 42,
  10, 24, 31, 41, 43, 9, 40, 33, 35, 44,
  13, 21, 38, 14, 36, 5, 39, 11, 7, 16,
  27, 28, 8, 18, 6, 47, 34, 45, 2
]

def yList : List ℕ := [
  0, 1, 25, 33, 26, 6, 11, 47, 36, 17,
  37, 41, 30, 20, 31, 18, 38, 15, 27, 28,
  9, 44, 34, 23, 43, 4, 40, 19, 13, 22,
  7, 8, 45, 5, 21, 3, 35, 14, 42, 12
]

def copyList : List ℕ := [
  0, 0, 0, 0, 1, 1, 1, 1, 0, 0,
  0, 0, 1, 0, 1, 1, 1, 1, 1, 0,
  0, 0, 1, 1, 1, 0, 0, 1, 0, 1,
  1, 0, 0, 0, 0, 1, 1, 1, 1, 0
]

def place (k : ℕ) : Fin 12 × I :=
  (⟨k/4%12,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def scheme : Plan 12 12 39 40 where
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

def cover : Shape 12 12 13 13 := ⟨axisA,axisB⟩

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

theorem unit_weights (x y : Fin 12) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem reduced {i z : ℕ} (f : Point.Forces Spur.board z) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 12 12 13 13 (2*i+2*z+36) := by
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
end MIPStar.Connes.Phase3Gap.DockTwelve

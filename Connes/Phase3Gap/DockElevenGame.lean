import Connes.Phase3Gap.ReefSpur
import Connes.Phase3Gap.ReachSlim

/-! A single square on 11 questions using conditional recovery on both sides. -/
namespace MIPStar.Connes.Phase3Gap.DockEleven
open Square Crown Tradeoff Slim
open Tradeoff.Single (Reply Plan)
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def leftList : List (Option (Fin 39)) := [
  some 0, some 0, some 34, some 13, some 1, some 22, some 36, some 14, some 31, none,
  some 9, some 5, some 2, none, some 23, some 8, some 29, none, some 27, some 35,
  some 11, some 26, some 4, some 15, some 32, some 21, some 10, some 30, some 16, some 3,
  some 25, some 12, some 33, some 20, some 38, some 28, some 19, some 37, some 24, some 17,
  some 6, none, some 7, some 18
]

def codeA : List (List (Fin 14)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 11, 12, 13, 11],
  [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 11],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 5, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 11, 12, 13, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 11, 12, 13, 11],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 7, 9, 10, 11, 12, 13],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 11, 13],
  [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 9]
]

def readA : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (0, 0), (0, 0)]
]

def axisA : Codec 11 14 where
  encode i u := (codeA.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readA.getD i.val []).getD v.val (0,0)

def rightList : List (Option (Fin 40)) := [
  some 0, some 1, some 32, some 36, none, some 6, some 27, some 12, some 39, some 20,
  none, some 24, some 33, some 28, some 22, some 9, some 21, none, some 15, some 7,
  some 31, some 34, some 38, some 23, some 29, some 2, some 5, some 18, some 19, some 4,
  some 37, some 17, some 25, some 3, some 26, some 35, some 13, some 10, some 30, some 14,
  some 8, none, some 16, some 11
]

def codeB : List (List (Fin 14)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 11, 13],
  [0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 9, 10, 11],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 11, 13],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 0, 2, 3, 4, 5, 3, 6, 7, 6, 8, 9, 10, 11, 12],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 7, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 11, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 10, 11, 12, 11, 13],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 9, 11]
]

def readB : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3), (0, 0), (0, 0)]
]

def axisB : Codec 11 14 where
  encode i u := (codeB.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (readB.getD i.val []).getD v.val (0,0)

def rAList : List J := [
  0, 0, 1, 0, 2, 1, 1, 1, 0, 2,
  1
]

def cBList : List J := [
  0, 2, 1, 1, 2, 1, 2, 1, 2, 1,
  1
]

def xList : List ℕ := [
  0, 4, 12, 29, 22, 11, 40, 42, 15, 10,
  26, 20, 31, 3, 7, 23, 28, 39, 43, 36,
  33, 25, 5, 14, 38, 30, 21, 18, 35, 16,
  27, 8, 24, 32, 2, 19, 6, 37, 34
]

def yList : List ℕ := [
  0, 1, 25, 33, 29, 26, 5, 19, 40, 15,
  37, 43, 7, 36, 39, 18, 42, 31, 27, 28,
  9, 16, 14, 23, 11, 32, 34, 6, 13, 24,
  38, 20, 2, 12, 21, 35, 3, 30, 22, 8
]

def copyList : List ℕ := [
  0, 0, 0, 0, 0, 1, 0, 1, 0, 1,
  0, 1, 1, 0, 1, 1, 1, 1, 1, 0,
  0, 0, 1, 1, 1, 0, 1, 1, 0, 0,
  1, 0, 1, 0, 0, 1, 1, 1, 1, 0
]

def place (k : ℕ) : Fin 11 × I :=
  (⟨k/4%11,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def scheme : Plan 11 11 39 40 where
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

def cover : Shape 11 11 14 14 := ⟨axisA,axisB⟩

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

theorem unit_weights (x y : Fin 11) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem reduced {i z : ℕ} (f : Point.Forces Spur.board z) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 11 11 14 14 (2*i+2*z+35) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer SpurBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+35 = Phase3Wing.Twill.Slim.point_loss i z 7 by
    unfold Phase3Wing.Twill.Slim.point_loss Phase3Wing.Twill.Slim.point_price; omega]
  exact Slim.reach_close Spur.equiv v.base.nontrivial v.base.central
    (Skiff.good _ (Bay.good _ _ (Branch.good _ _ hg))) (by decide) layout safeA safeB f h

#print axioms layout
#print axioms safeA
#print axioms safeB
#print axioms unit_weights
#print axioms reduced
end MIPStar.Connes.Phase3Gap.DockEleven

import Connes.Phase3Wing.IrisCheck
import Connes.Tradeoff.SingleRect

/-! Fit all sixty columns into a single Mermin–Peres layer with
no copies. The full compatibility condition is decided on the payload. -/
namespace MIPStar.Connes.Phase3Wing.IrisRoute
open Square Crown Tradeoff.SingleRect
set_option maxRecDepth 65536
set_option maxHeartbeats 7600000

def leftList : List (Option (Fin 49)) :=
  [some 25, none, some 44, some 13, none, some 47, some 27, some 21,
    some 8, some 12, some 37, some 41, some 23, some 18, some 34, some 24,
    some 5, some 31, some 46, some 48, some 10, some 17, some 2, some 16,
    some 26, some 14, some 1, some 35, some 29, some 43, some 36, some 45,
    some 9, some 6, some 3, some 22, some 28, some 15, some 4, some 33,
    some 0, some 7, none, some 40, some 32, some 30, some 38, some 39,
    some 11, some 42, some 19, some 20]

def rightList : List (Option (Fin 60)) :=
  [some 41, some 15, some 24, some 32, some 39, some 54, some 20, some 29,
    some 10, some 36, some 51, some 43, some 46, some 42, some 0, some 37,
    some 49, some 38, some 8, some 56, some 48, some 22, some 17, some 47,
    some 11, some 27, some 59, some 6, some 55, some 28, some 31, some 30,
    some 12, some 53, some 34, some 45, some 9, some 16, some 21, some 58,
    some 44, some 18, some 35, some 50, some 7, some 40, some 33, some 14,
    some 1, some 13, some 19, some 23, some 52, some 5, some 2, some 25,
    some 4, some 26, some 57, some 3]

def xList : List ℕ :=
  [40, 26, 22, 34, 38, 16, 33, 41, 8, 32, 20, 48, 9, 3,
    25, 37, 23, 21, 13, 50, 51, 7, 35, 12, 15, 0, 24, 6,
    36, 28, 45, 17, 44, 39, 14, 27, 30, 10, 46, 47, 43, 11,
    49, 29, 2, 31, 18, 5, 19]

def yList : List ℕ :=
  [14, 48, 54, 59, 56, 53, 27, 44, 18, 36, 8, 24, 32, 49,
    47, 1, 37, 22, 41, 50, 6, 38, 21, 51, 2, 55, 57, 25,
    29, 7, 31, 30, 3, 46, 34, 42, 9, 15, 17, 4, 45, 0,
    13, 11, 40, 35, 12, 23, 20, 16, 43, 10, 52, 33, 5, 28,
    19, 58, 39, 26]

def slot {n : ℕ} [NeZero n] (k : ℕ) : Fin n × I :=
  (⟨(k / 4) % n,Nat.mod_lt _ (NeZero.pos n)⟩,⟨k % 4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 13 15 49 60 where
  rA i := ⟨i.val % 3,Nat.mod_lt _ (by decide)⟩
  cB i := ⟨i.val % 3,Nat.mod_lt _ (by decide)⟩
  repA i := ⟨i.val,by omega⟩
  repB j := ⟨j.val,by omega⟩
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right v := rightList.getD (4*v.1.val+v.2.val) none
  x i := slot (xList.getD i.val 0)
  y j := slot (yList.getD j.val 0)

theorem layout : plan.Valid Iris.scheme :=
  plan.validate Iris.scheme (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def game : CGame := plan.cgame Iris.scheme

theorem unit_weights (x : Fin 13) (y : Fin 15) : game.toGame.w x y = 1 :=
  plan.cgame_weight Iris.scheme x y

#print axioms layout
#print axioms unit_weights
end MIPStar.Connes.Phase3Wing.IrisRoute

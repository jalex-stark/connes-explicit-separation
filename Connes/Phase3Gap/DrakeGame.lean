import Connes.Phase3Gap.GustFinish
import Connes.Phase3Gap.DrakeBoard
import Connes.Phase3Gap.ForkRecover
import Connes.Phase3Wing.TwillBundle
import Connes.Phase3Gap.WovenGame

/-! After fixing the two row anchors on each moved question, omit
one selector bit on a branch of six columns. To compare the
selectors against the same reference, use the opposite sign on
the three columns belonging to the middle matching. -/
namespace MIPStar.Connes.Phase3Gap.Drake
open Square Crown Tradeoff Bundle Bay
open Tradeoff.Single (Plan)
set_option maxHeartbeats 34000000
set_option maxRecDepth 65536

def gates : List (Option (Bay.Rule 39 40)) := [
  none, none, none,
  none, none, none,
  none, none, none,
  none, some ⟨2,1,2,18,1,1,21,1,none⟩, none,
  none, some ⟨2,0,23,9,1,1,8,0,some (24,0)⟩, some ⟨2,1,22,11,1,1,8,1,some (23,0)⟩,
  some ⟨2,1,24,11,1,1,8,1,some (28,0)⟩, some ⟨2,0,19,8,1,1,7,0,none⟩, none,
  some ⟨2,1,24,17,1,1,29,1,some (23,0)⟩, some ⟨2,0,19,3,1,1,9,0,some (24,0)⟩, none,
  none, some ⟨0,2,7,24,1,1,3,2,none⟩, none,
  some ⟨2,0,23,8,1,1,7,0,none⟩, some ⟨1,2,12,22,1,1,11,2,none⟩, some ⟨2,0,20,9,1,1,8,0,none⟩,
  some ⟨2,1,21,17,1,1,29,1,some (25,0)⟩, some ⟨1,2,14,21,1,1,5,2,none⟩, none,
  some ⟨2,1,25,15,1,1,36,1,some (21,0)⟩, none, none,
  some ⟨1,2,13,21,1,1,5,2,none⟩, some ⟨2,0,27,4,1,1,35,0,none⟩, none,
  none, none, none
]

def hidden : List (Option (Bay.Rule 40 39)) := [
  none, none, none,
  none, none, some ⟨1,0,5,0,0,0,0,0,none⟩,
  none, none, none,
  some ⟨1,0,8,0,0,0,0,0,none⟩, none, some ⟨1,0,8,0,1,1,1,0,none⟩,
  none, some ⟨1,0,4,0,1,1,1,0,none⟩, none,
  none, none, some ⟨1,0,29,0,1,1,1,0,none⟩,
  none, none, none,
  none, none, none,
  none, none, some ⟨1,0,29,0,2,2,2,0,none⟩,
  none, none, none,
  none, none, none,
  none, none, none,
  none, none, none,
  none
]

def rules : Bay.Code 39 40 := fun i => gates.getD i.val none
def columns : Bay.Code 40 39 := fun i => hidden.getD i.val none
def original := Bay.play DrakeBoard.board rules
def board := Skiff.game original columns

theorem ok : Bay.valid DrakeBoard.board rules := by decide +kernel
theorem accepted : Blend.safe DrakeBoard.plan Saber.table rules DrakeBoard.partner := by decide +kernel
def marks (y : Fin 40) : Bool := y.val == 11 || y.val == 13 || y.val == 17

theorem sync : Gust.same marks columns := by decide +kernel
theorem verified : Bay.valid (Skiff.dual (Gust.retag original marks)) columns := by decide +kernel

abbrev S : Relation 40 := Branch.preserve (m:=29) DrakeBoard.plan
abbrev S' : Relation 40 := Skiff.view columns S

theorem equiv : Compatible board (report rules) S' :=
  Gust.compatible verified sync (Bay.compatible _ _ ok (Branch.same _ _)) (by decide +kernel)

def firstA : List (List (Fin 40)) := [
  [0, 1, 2, 0, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 10, 13, 14, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 28, 28, 29, 29, 29, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38],
  [0, 0, 1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 20, 22, 23, 24, 23, 25, 26, 27, 28, 26, 29, 29, 29, 29, 30, 31, 32, 30, 33, 34, 35, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 19, 19, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 28, 28, 29, 30, 31, 29, 32, 33, 34, 32, 35, 36, 37, 35, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38],
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 22, 25, 26, 27, 28, 29, 30, 31, 29, 32, 33, 34, 32, 35, 36, 37, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
]

def lastA : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (0, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (3, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0)]
]

def decoderA : Axis 4 12 40 where
  slot := Woven.axisA.slot
  active := Woven.axisA.active
  number := Woven.axisA.number
  encode i u := (firstA.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (lastA.getD i.val []).getD v.val (0,0,0)
  active_slot := Woven.axisA.active_slot
  number_slot := Woven.axisA.number_slot

def placesA : List (Option (Fin 39)) := [
  some 10, some 13, some 0, some 27, some 28, some 5, some 6, some 32, none, none,
  some 20, some 31, some 22, some 36, none, some 35, some 11, some 8, some 33, some 25,
  some 19, none, some 16, some 21, some 23, some 15, some 3, some 0, some 29, none,
  some 9, some 7, none, some 14, some 18, some 30, none, none, some 1, some 12,
  some 4, some 37, some 2, some 34, some 17, some 24, some 26, some 38
]

def firstB : List (List (Fin 39)) := [
  [0, 1, 0, 2, 3, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 14, 14, 15, 16, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 30, 32, 33, 33, 34, 35, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 15, 15, 16, 17, 16, 18, 19, 20, 21, 22, 23, 24, 23, 25, 26, 26, 26, 26, 27, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 24, 24, 25, 26, 25, 27, 28, 29, 28, 30, 31, 31, 31, 31, 32, 33, 32, 34, 35, 36, 35, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 16, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 22, 21, 23, 24, 25, 26, 24, 27, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38]
]

def lastB : List (List Label) := [
  [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 3), (2, 2, 0), (2, 2, 2), (2, 2, 3), (2, 3, 0), (3, 0, 0), (0, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 1, 0), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 3), (3, 0, 0)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0)]
]

def decoderB : Axis 4 12 39 where
  slot := Woven.axisB.slot
  active := Woven.axisB.active
  number := Woven.axisB.number
  encode i u := (firstB.getD i.val []).getD (16*u.1.val+4*u.2.1.val+u.2.2.val) 0
  decode i v := (lastB.getD i.val []).getD v.val (0,0,0)
  active_slot := Woven.axisB.active_slot
  number_slot := Woven.axisB.number_slot

def placesB : List (Option (Fin 40)) := [
  some 39, some 38, some 1, some 0, none, some 36, some 21, some 25, some 3, some 26,
  some 30, none, some 13, some 2, some 12, some 4, none, some 31, some 22, some 9,
  none, some 32, some 8, some 6, some 20, some 15, some 24, some 23, some 19, some 18,
  none, some 35, some 29, none, some 11, some 5, some 7, some 27, some 10, some 28,
  some 33, none, none, some 17, some 34, some 37, some 14, some 16
]

def xList : List ℕ := [
  2, 38, 42, 26, 40, 5, 6, 31, 17, 30,
  0, 16, 39, 1, 33, 25, 22, 44, 34, 20,
  10, 23, 12, 24, 45, 19, 46, 3, 4, 28,
  35, 11, 7, 18, 43, 15, 13, 41, 47
]

def yList : List ℕ := [
  3, 2, 13, 8, 15, 35, 23, 36, 22, 19,
  38, 34, 14, 12, 46, 25, 47, 43, 29, 28,
  24, 6, 18, 27, 26, 7, 9, 37, 39, 32,
  10, 17, 21, 40, 44, 31, 5, 45, 1, 0
]

def copyList : List ℕ := [
  2, 2, 2, 27, 27, 27, 27, 27, 27, 2,
  2, 27, 27, 2, 27, 27, 27, 2, 2, 2,
  27, 2, 2, 2, 2, 2, 27, 27, 2, 27,
  27, 27, 27, 27, 27, 27, 27, 27, 27, 27
]

def cover : Shape 4 4 12 12 40 39 := ⟨Woven.outer,decoderA,decoderB⟩

def scheme : Plan 12 12 39 40 where
  rA := Woven.plan.rA
  cB := Woven.plan.cB
  repA := Woven.plan.repA
  repB := Woven.plan.repB
  left u := placesA.getD (4*u.1.val+u.2.val) none
  right u := placesB.getD (4*u.1.val+u.2.val) none
  x i := Woven.place (xList.getD i.val 0)
  y j := Woven.place (yList.getD j.val 0)
  pass i j := Woven.place (if i.val = 0 then copyList.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

theorem safeA : cover.left.SafeAs (report rules) scheme.left := by
  unfold Axis.SafeAs
  decide +kernel

theorem safeB : cover.right.SafeAs S' scheme.right := by
  unfold Axis.SafeAs S' S
  decide +kernel

theorem layout : scheme.Valid board :=
  scheme.validate board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem routed : ∀ i j, j ∈ board.choices i → covers scheme cover.reach i j := by
  have e : ∀ i, (board.choices i).all
      (fun j => decide (covers scheme cover.reach i j)) = true := by decide +kernel
  intro i j hj
  exact of_decide_eq_true (List.all_eq_true.mp (e i) j hj)

theorem routing : Routed cover scheme board 0 where
  layout := layout
  paths := Grid.routing (fun x i => Woven.firstPath.getD (3*x.val+i.val) (0,0))
    (fun j y => Woven.lastPath.getD (12*j.val+y.val) (0,0)) (by decide +kernel) (by decide +kernel)
  center := Or.inl (by decide +kernel)
  checks := routed

def small : CGame := game cover scheme board

theorem unit_weights (x y : Fin 4) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem base {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 37*C ≤ 16*2^z) :
    Point.Forces original z :=
  Fork.forces DrakeBoard.valid DrakeBoard.ready accepted ok h e

#print axioms ok
#print axioms accepted
#print axioms verified
#print axioms equiv
#print axioms routing
#print axioms unit_weights
#print axioms base
#print axioms sync
end MIPStar.Connes.Phase3Gap.Drake

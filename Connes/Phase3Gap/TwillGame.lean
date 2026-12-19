import Connes.Phase3Gap.TwillBoard
import Connes.Phase3Gap.BayRecover
import Connes.Phase3Gap.GlideRecover
import Connes.Phase3Gap.BaySlim
import Connes.Tradeoff.Single10

/-! A single square on ten questions per player. Swapping slots two
and twenty-six distributes the conditional rows over all questions. -/
namespace MIPStar.Connes.Phase3Gap.Twill
open Square Crown Tradeoff Slim
open Tradeoff.Single (Reply Plan)
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def gates : List (Option (Bay.Rule 39 40)) := [
  none, none, none,
  none, none, none,
  none, none, none,
  none, some ⟨2,1,2,18,1,1,21,1,none⟩, none,
  none, some ⟨2,0,23,9,1,1,8,0,some (24,0)⟩, some ⟨2,1,22,11,1,1,8,1,some (23,0)⟩,
  some ⟨2,1,24,11,1,1,8,1,some (28,0)⟩, some ⟨2,0,19,8,1,1,7,0,none⟩, none,
  none, some ⟨2,0,19,3,1,1,9,0,some (24,0)⟩, none,
  none, some ⟨0,2,7,24,1,1,3,2,none⟩, none,
  some ⟨2,0,23,8,1,1,7,0,none⟩, some ⟨2,1,22,12,1,1,7,1,none⟩, some ⟨2,0,20,9,1,1,8,0,none⟩,
  some ⟨2,1,21,17,1,1,18,1,some (25,0)⟩, some ⟨1,2,14,21,1,1,5,2,none⟩, none,
  none, none, none,
  some ⟨1,2,13,21,1,1,5,2,none⟩, some ⟨2,0,27,4,1,1,35,0,none⟩, none,
  none, none, none
]

def rules : Bay.Code 39 40 := fun i => gates.getD i.val none

theorem ok : Bay.valid TwillBoard.board rules := by decide +kernel

def board := Bay.play TwillBoard.board rules
abbrev S : Bundle.Relation 40 := Branch.preserve (m:=29) TwillBoard.plan

theorem equiv : Bundle.Compatible board (Bay.report rules) S :=
  Bay.compatible _ _ ok (Branch.same _ _)

def encoderA : List (List (Fin 15)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 7, 10, 11, 12, 10],
  [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 11],
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 11]
]

def decoderA : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (0, 0), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (0, 0)],
  [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (0, 0)]
]

def axisA : Codec 10 15 where
  encode i u := (encoderA.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (decoderA.getD i.val []).getD v.val (0,0)

def encoderB : List (List (Fin 15)) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14],
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 12, 14]
]

def decoderB : List (List Reply) := [
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2), (3, 3), (0, 0)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)]
]

def axisB : Codec 10 15 where
  encode i u := (encoderB.getD i.val []).getD (4*u.1.val+u.2.val) 0
  decode i v := (decoderB.getD i.val []).getD v.val (0,0)

def xList : List ℕ := [
  0, 8, 24, 2, 1, 32, 38, 21, 9, 20,
  29, 10, 6, 7, 35, 26, 39, 37, 19, 17,
  14, 12, 33, 18, 31, 13, 3, 23, 36, 28,
  27, 34, 16, 11, 30, 25, 22, 5, 15
]

def leftList : List (Option (Fin 39)) := [
  some 0, some 4, some 3, some 26, some 0, some 37, some 12, some 13, some 1, some 8,
  some 11, some 33, some 21, some 25, some 20, some 38, some 32, some 19, some 23, some 18,
  some 9, some 7, some 36, some 27, some 2, some 35, some 15, some 30, some 29, some 10,
  some 34, some 24, some 5, some 22, some 31, some 14, some 28, some 17, some 6, some 16
]

def cover : Shape 10 10 15 15 := ⟨axisA,axisB⟩

def scheme : Plan 10 10 39 40 where
  rA := Single10.plan.rA
  cB := Single10.plan.cB
  repA := Single10.plan.repA
  repB := Single10.plan.repB
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right := Single10.plan.right
  x i := Single10.toSlotA (xList.getD i.val 0)
  y := Single10.plan.y
  pass i j := Single10.toSlotA (if i.val = 0 then Single10.pass0List.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

theorem safeA : cover.left.SafeAs (Bay.report rules) scheme.left := by
  unfold Codec.SafeAs
  decide +kernel

theorem safeB : cover.right.SafeAs S scheme.right := by
  unfold Codec.SafeAs S
  decide +kernel

theorem layout : scheme.Valid board :=
  scheme.validate board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def small : CGame := game cover scheme board

theorem unit_weights (x y : Fin 10) : small.toGame.w x y = 1 := uniform _ _ _ _ _

theorem glide {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 9*C ≤ 8*2^z) :
    Point.Forces TwillBoard.board z :=
  Glide.forces TwillBoard.valid TwillBoard.ready h e

theorem point_at {i z : ℕ} (f : Point.Forces TwillBoard.board z) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 10 10 15 15 (2*i+2*z+53) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer TwillBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+53 = point_loss i (z+7) 7 by unfold point_loss point_price; omega]
  exact Slim.weak_close equiv v.base.nontrivial v.base.central
    (Bay.good _ _ (Branch.good _ _ hg)) (by decide) layout safeA safeB (Bay.forces ok f) h

#print axioms ok
#print axioms layout
#print axioms unit_weights
#print axioms glide
#print axioms point_at
end MIPStar.Connes.Phase3Gap.Twill

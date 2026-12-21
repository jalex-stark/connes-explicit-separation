import Connes.Phase3Gap.SlimSigns
import Connes.Phase3Gap.Minor
import Connes.Braid.Vector
import Connes.Phase3Gap.Chord
import Connes.BlockBias.SaberVector
import Connes.SaberSeal
import Connes.Braid.FrameCycles
import Connes.Phase3Gap.Six
import Connes.Braid.FrameEdges
import Connes.FocusWitness
import Connes.SaberEdges
import Connes.BlockBias.SaberRead
import Connes.BlockBias.SaberPeriod
import Connes.Phase3Gap.Sectors
import Connes.Phase3Gap.TightTurn
import Connes.Weft.Equal
import Connes.Fold65Edges
import Connes.CrownLetters
import Connes.CarryShift
import Connes.Accel.Walk
import Connes.HingeExtract
import Connes.HingeGames
import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget
import Connes.SkewSwing
import Connes.DoubleGames
import Connes.Tradeoff.Shard55
import Connes.Tradeoff.Single10
import Connes.Tradeoff.Single11
import Connes.Tradeoff.Single13x8
import Connes.Tradeoff.Single14x8
import Connes.Tradeoff.Single17x12
import Connes.Tradeoff.SingleWing
import Connes.Phase3Obstruction.Short
import Connes.Phase3Obstruction.Rate
import Connes.Phase3Obstruction.Pump
import Connes.Phase3Obstruction.Fund
import Connes.Phase3Obstruction.Start
import Connes.Phase3Obstruction.Stage
import Connes.Phase3Obstruction.Distance
import Connes.Phase3Obstruction.Quad
import Connes.SkewHeat

/-! Redistribute the Single11 payload by the color and outcome of
each slot, using at most 1 live slots for Alice and 1 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Ash
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2
]

def leftList : List (Option (Fin 41)) := [
  some 0, none, none, none, some 16, none, none, none, some 33, none,
  none, none, some 1, none, none, none, none, some 25, none, none,
  none, some 19, none, none, none, some 7, none, none, none, some 26,
  none, none, none, none, some 18, none, none, none, some 29, none,
  none, none, some 37, none, none, none, some 17, none, none, none,
  none, some 36, none, none, none, some 32, none, none, none, some 21,
  some 0, none, none, none, some 14, none, none, none, some 2, none,
  none, none, some 22, none, none, none, none, some 12, none, none,
  none, some 8, none, none, none, some 28, none, none, none, some 40,
  none, none, none, none, none, some 5, none, none, none, some 11,
  none, none, none, some 35, none, none, none, some 30, none, none,
  some 24, none, none, none, some 15, none, none, none, some 31, none,
  some 3, none, none, none, some 9, none, none, none, some 20, none,
  none, none, none, some 38, none, none, none, some 39, none, none,
  none, some 13, none, none, none, none, some 6, none, none, none,
  some 10, none, none, none, some 4, none, none, none, none, some 34,
  none, none, none, some 23, none, none, none, some 27
]

def rightList : List (Option (Fin 41)) := [
  some 12, none, none, none, some 20, none, none, none, some 1, none,
  none, none, some 27, none, none, none, none, none, some 23, none,
  none, none, some 15, none, none, none, some 29, none, none, none,
  some 4, none, none, none, none, some 32, none, none, none, some 37,
  none, none, none, some 38, none, none, none, some 36, none, some 26,
  none, none, none, some 9, none, none, none, some 17, none, none,
  some 21, none, none, none, some 14, none, none, none, some 24, none,
  none, none, some 0, none, none, none, none, some 5, none, none,
  none, some 22, none, none, none, some 11, none, none, none, some 6,
  none, none, none, none, some 7, none, none, none, some 25, none,
  none, none, some 3, none, none, none, some 13, none, none, none,
  none, some 39, none, none, none, some 31, none, none, none, some 40,
  some 2, none, none, none, some 16, none, none, none, some 10, none,
  none, none, none, some 18, none, none, none, some 30, none, none,
  none, some 33, none, none, none, none, some 28, none, none, none,
  some 8, none, none, none, some 19, none, none, none, none, some 35,
  none, none, none, some 34
]

def xList : List ℕ := [
  0, 12, 68, 120, 154, 95, 146, 25, 81, 124,
  150, 99, 77, 141, 64, 114, 4, 46, 34, 21,
  128, 59, 72, 163, 110, 17, 29, 167, 85, 38,
  107, 118, 55, 8, 159, 103, 51, 42, 133, 137,
  89
]

def yList : List ℕ := [
  72, 8, 120, 102, 30, 77, 89, 94, 150, 53,
  128, 85, 0, 106, 64, 22, 124, 57, 133, 154,
  4, 60, 81, 18, 68, 98, 49, 12, 146, 26,
  137, 115, 35, 141, 163, 159, 47, 39, 43, 111,
  119
]

def pass0List : List ℕ := [
  0, 0, 0, 60, 60, 0, 0, 60, 60, 0,
  0, 0, 0, 60, 0, 60, 0, 0, 0, 60,
  0, 0, 0, 60, 0, 60, 0, 0, 60, 60,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0
]

def placeA (k : ℕ) : Fin 42 × I :=
  (⟨k/4%42,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 41 × I :=
  (⟨k/4%41,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 42 41 41 41 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 15, 30 ].getD i.val 0
  repB j := [ 0, 15, 30 ].getD j.val 0
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right v := rightList.getD (4*v.1.val+v.2.val) none
  x i := placeA (xList.getD i.val 0)
  y j := placeB (yList.getD j.val 0)
  pass i j := placeA (if i.val = 0 then pass0List.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

theorem layout : plan.Valid Weft.Equal.board :=
  plan.validate Weft.Equal.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def shape : Shape 42 41 7 7 := ⟨codec 7 plan.left,codec 7 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Weft.Equal.board
theorem unit_weights (x : Fin 42) (y : Fin 41) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Ash

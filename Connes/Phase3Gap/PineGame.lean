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
each slot, using at most 3 live slots for Alice and 3 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Pine
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 1, 1, 1, 1, 1,
  2, 2, 2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 1, 1, 1, 1, 1,
  2, 2, 2, 2
]

def leftList : List (Option (Fin 41)) := [
  some 0, some 19, some 37, none, some 16, some 7, some 17, none, some 33, some 26,
  none, some 36, some 1, none, some 18, some 32, none, some 25, some 29, some 21,
  some 0, some 8, none, some 35, some 14, some 28, none, some 30, some 2, some 40,
  some 24, none, some 22, none, some 15, some 5, none, some 12, some 31, some 11,
  some 3, some 39, some 4, none, some 9, some 13, none, some 34, some 20, none,
  some 6, some 23, none, some 38, some 10, some 27
]

def rightList : List (Option (Fin 41)) := [
  some 12, none, some 15, some 38, some 20, none, some 29, some 36, some 1, some 26,
  some 4, none, some 27, some 9, none, some 32, none, some 17, some 23, some 37,
  some 21, some 22, some 3, none, some 14, some 11, some 13, none, some 24, some 6,
  none, some 39, some 0, none, some 7, some 31, none, some 5, some 25, some 40,
  some 2, some 30, some 19, none, some 16, some 33, none, some 35, some 10, none,
  some 28, some 34, none, some 18, some 8, none
]

def xList : List ℕ := [
  0, 12, 28, 40, 42, 35, 50, 5, 21, 44,
  54, 39, 37, 45, 24, 34, 4, 6, 14, 1,
  48, 19, 32, 51, 30, 17, 9, 55, 25, 18,
  27, 38, 15, 8, 47, 23, 11, 2, 53, 41,
  29
]

def yList : List ℕ := [
  32, 8, 40, 22, 10, 37, 29, 34, 54, 13,
  48, 25, 0, 26, 24, 2, 44, 17, 53, 42,
  4, 20, 21, 18, 28, 38, 9, 12, 50, 6,
  41, 35, 15, 45, 51, 47, 7, 19, 3, 31,
  39
]

def pass0List : List ℕ := [
  0, 0, 0, 20, 20, 0, 0, 20, 20, 0,
  0, 0, 0, 20, 0, 20, 0, 0, 0, 20,
  0, 0, 0, 20, 0, 20, 0, 0, 20, 20,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0
]

def placeA (k : ℕ) : Fin 14 × I :=
  (⟨k/4%14,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 14 × I :=
  (⟨k/4%14,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 14 14 41 41 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 5, 10 ].getD i.val 0
  repB j := [ 0, 5, 10 ].getD j.val 0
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

def shape : Shape 14 14 13 13 := ⟨codec 13 plan.left,codec 13 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Weft.Equal.board
theorem unit_weights (x : Fin 14) (y : Fin 14) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Pine

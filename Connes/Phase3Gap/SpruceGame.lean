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

/-! Redistribute the Single14x8 payload by the color and outcome of
each slot, using at most 3 live slots for Alice and 3 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Spruce
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 0, 1, 1, 1, 1,
  1, 1, 1, 2, 2, 2, 2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 0, 1, 1, 1, 1,
  2
]

def leftList : List (Option (Fin 51)) := [
  some 0, some 25, some 21, none, some 3, some 37, some 41, none, some 29, none,
  some 13, some 15, some 20, none, some 34, some 38, some 16, some 36, none, some 43,
  none, some 23, some 28, some 45, some 0, some 44, some 46, none, some 1, some 26,
  none, some 31, some 32, some 4, none, some 33, some 5, none, some 35, some 24,
  some 2, none, some 47, some 22, none, some 42, some 8, some 30, none, some 7,
  some 12, none, some 0, none, some 14, some 48, some 40, none, some 6, some 50,
  some 17, some 10, some 39, none, some 9, some 19, none, some 49, none, some 11,
  some 27, some 18
]

def rightList : List (Option (Fin 31)) := [
  some 1, some 6, none, some 15, some 23, some 13, none, some 30, some 21, none,
  some 12, some 19, some 9, none, some 10, some 7, none, some 28, some 2, none,
  none, some 27, some 16, none, some 0, some 25, some 11, none, some 4, some 8,
  none, some 5, some 14, none, some 20, some 24, none, some 3, some 29, some 26,
  some 17, some 18, some 22, none
]

def xList : List ℕ := [
  0, 28, 40, 4, 33, 36, 58, 49, 46, 64,
  61, 69, 50, 10, 54, 11, 16, 60, 71, 65,
  12, 2, 43, 21, 39, 1, 29, 70, 22, 8,
  47, 31, 32, 35, 14, 38, 17, 5, 15, 62,
  56, 6, 45, 19, 25, 23, 26, 42, 55, 67,
  59
]

def yList : List ℕ := [
  24, 0, 18, 37, 28, 31, 1, 15, 29, 12,
  14, 26, 10, 5, 32, 3, 22, 40, 41, 11,
  34, 8, 42, 4, 35, 25, 39, 21, 17, 38,
  7
]

def pass0List : List ℕ := [
  0, 0, 24, 0, 0, 52, 0, 52, 0, 0,
  24, 24, 24, 0, 0, 52, 24, 0, 0, 52,
  24, 0, 24, 0, 52, 0, 52, 0, 0, 24,
  52
]

def placeA (k : ℕ) : Fin 18 × I :=
  (⟨k/4%18,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 11 × I :=
  (⟨k/4%11,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 18 11 51 31 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 6, 13 ].getD i.val 0
  repB j := [ 0, 6, 10 ].getD j.val 0
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right v := rightList.getD (4*v.1.val+v.2.val) none
  x i := placeA (xList.getD i.val 0)
  y j := placeB (yList.getD j.val 0)
  pass i j := placeA (if i.val = 0 then pass0List.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

theorem layout : plan.Valid Single14x8.baseBoard :=
  plan.validate Single14x8.baseBoard
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def shape : Shape 18 11 13 13 := ⟨codec 13 plan.left,codec 13 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Single14x8.baseBoard
theorem unit_weights (x : Fin 18) (y : Fin 11) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Spruce

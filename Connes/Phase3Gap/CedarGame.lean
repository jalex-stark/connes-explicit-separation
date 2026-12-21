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

/-! Redistribute the Single17x12 payload by the color and outcome of
each slot, using at most 2 live slots for Alice and 2 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Cedar
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 2, 2
]

def leftList : List (Option (Fin 65)) := [
  some 0, none, none, some 36, some 49, none, none, some 59, some 48, none,
  none, some 57, some 22, none, none, some 30, some 50, none, none, some 29,
  some 41, none, none, some 17, none, some 56, some 16, none, none, some 38,
  some 27, none, none, some 10, some 21, none, none, some 37, some 13, none,
  none, some 45, some 24, none, none, some 54, none, none, some 0, none,
  some 19, none, some 63, none, some 3, none, some 12, none, some 20, none,
  some 5, none, some 40, none, some 18, none, some 35, none, some 6, none,
  some 23, none, none, some 46, none, some 52, none, some 31, none, some 33,
  none, some 51, none, some 25, none, some 28, none, some 11, none, some 15,
  none, some 26, none, some 4, none, some 8, some 0, none, some 60, none,
  some 1, none, some 61, none, some 14, none, some 34, none, some 2, none,
  some 42, none, some 7, none, some 64, none, none, some 55, none, some 39,
  none, some 62, none, some 43, none, some 58, none, some 53, none, some 44,
  none, some 32, none, some 9, none, some 47
]

def rightList : List (Option (Fin 45)) := [
  some 0, none, some 14, none, some 38, some 17, none, none, some 19, some 36,
  none, none, some 23, some 27, none, none, some 41, some 34, none, none,
  some 13, some 15, none, none, none, none, some 3, some 10, none, none,
  some 39, some 40, none, none, some 33, some 29, none, none, some 32, some 37,
  none, none, some 6, some 2, some 1, none, some 24, none, some 16, none,
  some 4, none, some 20, none, some 18, none, some 35, none, some 12, none,
  some 5, none, some 25, none, none, some 31, none, some 7, none, some 42,
  none, some 44, none, some 11, none, some 9, none, some 43, none, some 21,
  none, some 30, none, some 26, some 22, none, some 8, none, none, some 28,
  none, none
]

def xList : List ℕ := [
  0, 100, 108, 54, 93, 60, 68, 112, 95, 133,
  33, 87, 56, 38, 104, 89, 26, 23, 64, 50,
  58, 34, 12, 70, 42, 83, 91, 30, 85, 19,
  15, 77, 131, 79, 106, 66, 3, 37, 29, 119,
  62, 20, 110, 123, 129, 41, 73, 135, 8, 4,
  16, 81, 75, 127, 45, 117, 25, 11, 125, 7,
  98, 102, 121, 52, 114
]

def yList : List ℕ := [
  0, 44, 43, 26, 50, 60, 42, 67, 86, 75,
  27, 73, 58, 20, 2, 21, 48, 5, 54, 8,
  52, 79, 84, 12, 46, 62, 83, 13, 89, 35,
  81, 65, 38, 34, 17, 56, 9, 39, 4, 30,
  31, 16, 69, 77, 71
]

def pass0List : List ℕ := [
  0, 0, 96, 48, 48, 0, 48, 96, 48, 96,
  96, 0, 48, 0, 48, 0, 0, 0, 48, 0,
  0, 96, 0, 0, 48, 48, 96, 0, 0, 96,
  0, 0, 48, 48, 0, 0, 0, 96, 0, 48,
  96, 0, 0, 0, 96
]

def placeA (k : ℕ) : Fin 34 × I :=
  (⟨k/4%34,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 23 × I :=
  (⟨k/4%23,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 34 23 65 45 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 12, 24 ].getD i.val 0
  repB j := [ 0, 11, 21 ].getD j.val 0
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right v := rightList.getD (4*v.1.val+v.2.val) none
  x i := placeA (xList.getD i.val 0)
  y j := placeB (yList.getD j.val 0)
  pass i j := placeA (if i.val = 0 then pass0List.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

theorem layout : plan.Valid Single17x12.baseBoard :=
  plan.validate Single17x12.baseBoard
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def shape : Shape 34 23 10 10 := ⟨codec 10 plan.left,codec 10 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Single17x12.baseBoard
theorem unit_weights (x : Fin 34) (y : Fin 23) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Cedar

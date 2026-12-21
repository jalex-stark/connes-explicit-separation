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
each slot, using at most 3 live slots for Alice and 3 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Maple
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
  1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
  2, 2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
  1, 1, 1, 1, 1, 2
]

def leftList : List (Option (Fin 65)) := [
  some 0, some 10, none, some 29, some 49, some 37, none, some 17, some 48, some 45,
  some 16, none, some 22, some 54, some 27, none, some 50, none, some 21, some 36,
  some 41, none, some 13, some 59, none, some 56, some 24, some 57, none, some 38,
  none, some 30, some 0, some 51, some 35, none, some 63, some 28, some 23, none,
  some 12, some 15, none, some 52, some 5, some 4, none, some 33, some 18, none,
  some 19, some 25, some 6, none, some 3, some 11, none, some 46, some 20, some 26,
  none, some 31, some 40, some 8, some 0, some 58, some 64, none, some 1, some 44,
  none, some 39, some 14, some 9, none, some 43, some 2, none, some 60, some 53,
  some 7, none, some 61, some 32, none, some 55, some 34, some 47, none, some 62,
  some 42, none
]

def rightList : List (Option (Fin 45)) := [
  some 0, some 15, some 33, none, some 38, none, some 32, some 10, some 19, none,
  some 6, some 40, some 23, none, some 14, some 29, some 41, some 17, none, some 37,
  some 13, some 36, none, some 2, none, some 27, some 3, none, none, some 34,
  some 39, none, some 1, some 11, some 25, none, some 16, some 43, none, some 7,
  some 20, some 30, none, some 44, some 35, none, some 24, some 9, some 5, none,
  some 4, some 21, none, some 31, some 18, some 26, none, some 42, some 12, none,
  some 22, some 28, some 8, none
]

def xList : List ℕ := [
  0, 68, 76, 54, 45, 44, 52, 80, 63, 73,
  1, 55, 40, 22, 72, 41, 10, 7, 48, 50,
  58, 18, 12, 38, 26, 51, 59, 14, 37, 3,
  31, 61, 83, 47, 86, 34, 19, 5, 29, 71,
  62, 20, 90, 75, 69, 9, 57, 87, 8, 4,
  16, 33, 43, 79, 13, 85, 25, 27, 65, 23,
  78, 82, 89, 36, 66
]

def yList : List ℕ := [
  0, 32, 23, 26, 50, 48, 10, 39, 62, 47,
  7, 33, 58, 20, 14, 1, 36, 17, 54, 8,
  40, 51, 60, 12, 46, 34, 55, 25, 61, 15,
  41, 53, 6, 2, 29, 44, 21, 19, 4, 30,
  11, 16, 57, 37, 43
]

def pass0List : List ℕ := [
  0, 0, 64, 32, 32, 0, 32, 64, 32, 64,
  64, 0, 32, 0, 32, 0, 0, 0, 32, 0,
  0, 64, 0, 0, 32, 32, 64, 0, 0, 64,
  0, 0, 32, 32, 0, 0, 0, 64, 0, 32,
  64, 0, 0, 0, 64
]

def placeA (k : ℕ) : Fin 23 × I :=
  (⟨k/4%23,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 16 × I :=
  (⟨k/4%16,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 23 16 65 45 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 8, 16 ].getD i.val 0
  repB j := [ 0, 8, 15 ].getD j.val 0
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

def shape : Shape 23 16 13 13 := ⟨codec 13 plan.left,codec 13 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Single17x12.baseBoard
theorem unit_weights (x : Fin 23) (y : Fin 16) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Maple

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
each slot, using at most 2 live slots for Alice and 2 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Aspen
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
  1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
  2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
  1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
  2, 2
]

def leftList : List (Option (Fin 41)) := [
  some 0, none, some 18, none, some 16, none, some 29, none, some 33, none,
  some 37, none, some 1, none, some 17, none, none, some 25, none, some 36,
  none, some 19, none, some 32, none, some 7, none, some 21, none, some 26,
  none, none, some 0, none, none, some 5, some 14, none, none, some 11,
  some 2, none, none, some 35, some 22, none, none, some 30, none, some 12,
  some 24, none, none, some 8, some 15, none, none, some 28, some 31, none,
  none, some 40, none, none, some 3, none, some 6, none, some 9, none,
  some 10, none, some 20, none, some 4, none, none, some 38, none, some 34,
  none, some 39, none, some 23, none, some 13, none, some 27
]

def rightList : List (Option (Fin 41)) := [
  some 12, none, none, some 32, some 20, none, none, some 37, some 1, none,
  none, some 38, some 27, none, none, some 36, none, some 26, some 23, none,
  none, some 9, some 15, none, none, some 17, some 29, none, none, none,
  some 4, none, some 21, none, some 7, none, some 14, none, some 25, none,
  some 24, none, some 3, none, some 0, none, some 13, none, none, some 5,
  none, some 39, none, some 22, none, some 31, none, some 11, none, some 40,
  none, some 6, none, none, some 2, none, some 28, none, some 16, none,
  some 8, none, some 10, none, some 19, none, none, some 18, none, some 35,
  none, some 30, none, some 34, none, some 33, none, none
]

def xList : List ℕ := [
  0, 12, 40, 64, 74, 35, 66, 25, 53, 68,
  70, 39, 49, 85, 36, 54, 4, 14, 2, 21,
  72, 27, 44, 83, 50, 17, 29, 87, 57, 6,
  47, 58, 23, 8, 79, 43, 19, 10, 77, 81,
  61
]

def yList : List ℕ := [
  44, 8, 64, 42, 30, 49, 61, 34, 70, 21,
  72, 57, 0, 46, 36, 22, 68, 25, 77, 74,
  4, 32, 53, 18, 40, 38, 17, 12, 66, 26,
  81, 55, 3, 85, 83, 79, 15, 7, 11, 51,
  59
]

def pass0List : List ℕ := [
  0, 0, 0, 32, 32, 0, 0, 32, 32, 0,
  0, 0, 0, 32, 0, 32, 0, 0, 0, 32,
  0, 0, 0, 32, 0, 32, 0, 0, 32, 32,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0
]

def placeA (k : ℕ) : Fin 22 × I :=
  (⟨k/4%22,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 22 × I :=
  (⟨k/4%22,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 22 22 41 41 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 8, 16 ].getD i.val 0
  repB j := [ 0, 8, 16 ].getD j.val 0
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

def shape : Shape 22 22 10 10 := ⟨codec 10 plan.left,codec 10 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Weft.Equal.board
theorem unit_weights (x : Fin 22) (y : Fin 22) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Aspen

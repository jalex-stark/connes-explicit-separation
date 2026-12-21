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

/-! Redistribute the Single10 payload by the color and outcome of
each slot, using at most 2 live slots for Alice and 2 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Elm
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
  1, 1, 1, 1, 2, 2, 2, 2, 2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
  1, 1, 1, 1, 2, 2, 2, 2, 2, 2
]

def leftList : List (Option (Fin 39)) := [
  some 0, none, some 15, none, some 21, none, some 20, none, some 2, none,
  some 3, none, some 28, none, some 6, none, none, some 4, none, some 26,
  none, some 25, none, some 38, none, some 35, none, some 30, none, some 17,
  none, some 16, some 0, none, some 12, none, some 32, none, some 23, none,
  some 29, none, some 34, none, none, some 37, none, some 13, none, some 19,
  none, some 18, none, some 10, none, some 24, some 1, none, some 11, none,
  some 9, none, some 36, none, some 5, none, some 31, none, none, some 8,
  none, some 33, none, some 7, none, some 27, none, some 22, none, some 14
]

def rightList : List (Option (Fin 40)) := [
  some 6, none, some 16, none, some 3, none, some 25, none, some 2, none,
  some 26, none, some 12, none, some 28, none, none, some 13, none, some 34,
  none, some 27, none, some 37, none, some 29, none, some 32, none, some 22,
  none, some 31, some 1, none, some 4, none, some 0, none, some 7, none,
  some 14, none, some 20, none, none, some 18, none, some 35, none, some 24,
  none, some 33, none, some 11, none, some 36, some 15, none, some 5, none,
  some 8, none, some 17, none, some 9, none, some 23, none, none, some 10,
  none, some 30, none, some 21, none, some 38, none, some 19, none, some 39
]

def xList : List ℕ := [
  0, 56, 8, 10, 17, 64, 14, 73, 69, 60,
  53, 58, 34, 47, 79, 2, 31, 29, 51, 49,
  6, 4, 77, 38, 55, 21, 19, 75, 12, 40,
  27, 66, 36, 71, 42, 25, 62, 45, 23
]

def yList : List ℕ := [
  36, 32, 8, 4, 34, 58, 0, 38, 60, 64,
  69, 53, 12, 17, 40, 56, 2, 62, 45, 77,
  42, 73, 29, 66, 49, 6, 10, 21, 14, 25,
  71, 31, 27, 51, 19, 47, 55, 23, 75, 79
]

def pass0List : List ℕ := [
  0, 0, 0, 0, 32, 32, 0, 32, 0, 0,
  0, 0, 0, 0, 0, 0, 32, 32, 0, 0,
  32, 0, 0, 32, 0, 32, 32, 0, 32, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

def placeA (k : ℕ) : Fin 20 × I :=
  (⟨k/4%20,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 20 × I :=
  (⟨k/4%20,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 20 20 39 40 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 8, 14 ].getD i.val 0
  repB j := [ 0, 8, 14 ].getD j.val 0
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right v := rightList.getD (4*v.1.val+v.2.val) none
  x i := placeA (xList.getD i.val 0)
  y j := placeB (yList.getD j.val 0)
  pass i j := placeA (if i.val = 0 then pass0List.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

theorem layout : plan.Valid Saber39x40.board :=
  plan.validate Saber39x40.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def shape : Shape 20 20 10 10 := ⟨codec 10 plan.left,codec 10 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Saber39x40.board
theorem unit_weights (x : Fin 20) (y : Fin 20) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Elm

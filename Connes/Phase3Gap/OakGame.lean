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
each slot, using at most 1 live slots for Alice and 1 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Oak
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2
]

def leftList : List (Option (Fin 39)) := [
  some 0, none, none, none, some 21, none, none, none, some 2, none,
  none, none, some 28, none, none, none, none, some 4, none, none,
  none, some 25, none, none, none, some 35, none, none, none, some 17,
  none, none, none, none, some 15, none, none, none, some 20, none,
  none, none, some 3, none, none, none, some 6, none, none, none,
  none, some 26, none, none, none, some 38, none, none, none, some 30,
  none, none, none, some 16, some 0, none, none, none, some 32, none,
  none, none, some 29, none, none, none, none, some 37, none, none,
  none, some 19, none, none, none, some 10, none, none, none, none,
  some 12, none, none, none, some 23, none, none, none, some 34, none,
  none, none, none, some 13, none, none, none, some 18, none, none,
  none, some 24, some 1, none, none, none, some 9, none, none, none,
  some 5, none, none, none, none, some 8, none, none, none, some 7,
  none, none, none, some 22, none, none, none, none, some 11, none,
  none, none, some 36, none, none, none, some 31, none, none, none,
  none, some 33, none, none, none, some 27, none, none, none, some 14
]

def rightList : List (Option (Fin 40)) := [
  some 6, none, none, none, some 3, none, none, none, some 2, none,
  none, none, some 12, none, none, none, none, some 13, none, none,
  none, some 27, none, none, none, some 29, none, none, none, some 22,
  none, none, none, none, some 16, none, none, none, some 25, none,
  none, none, some 26, none, none, none, some 28, none, none, none,
  none, some 34, none, none, none, some 37, none, none, none, some 32,
  none, none, none, some 31, some 1, none, none, none, some 0, none,
  none, none, some 14, none, none, none, none, some 18, none, none,
  none, some 24, none, none, none, some 11, none, none, none, none,
  some 4, none, none, none, some 7, none, none, none, some 20, none,
  none, none, none, some 35, none, none, none, some 33, none, none,
  none, some 36, some 15, none, none, none, some 8, none, none, none,
  some 9, none, none, none, none, some 10, none, none, none, some 21,
  none, none, none, some 19, none, none, none, none, some 5, none,
  none, none, some 17, none, none, none, some 23, none, none, none,
  none, some 30, none, none, none, some 38, none, none, none, some 39
]

def xList : List ℕ := [
  0, 112, 8, 42, 17, 120, 46, 129, 125, 116,
  85, 138, 90, 103, 159, 34, 63, 29, 107, 81,
  38, 4, 133, 94, 111, 21, 51, 155, 12, 72,
  59, 146, 68, 151, 98, 25, 142, 77, 55
]

def yList : List ℕ := [
  68, 64, 8, 4, 90, 138, 0, 94, 116, 120,
  125, 85, 12, 17, 72, 112, 34, 142, 77, 133,
  98, 129, 29, 146, 81, 38, 42, 21, 46, 25,
  151, 63, 59, 107, 51, 103, 111, 55, 155, 159
]

def pass0List : List ℕ := [
  0, 0, 0, 0, 64, 64, 0, 64, 0, 0,
  0, 0, 0, 0, 0, 0, 64, 64, 0, 0,
  64, 0, 0, 64, 0, 64, 64, 0, 64, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

def placeA (k : ℕ) : Fin 40 × I :=
  (⟨k/4%40,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 40 × I :=
  (⟨k/4%40,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 40 40 39 40 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 16, 28 ].getD i.val 0
  repB j := [ 0, 16, 28 ].getD j.val 0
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

def shape : Shape 40 40 7 7 := ⟨codec 7 plan.left,codec 7 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Saber39x40.board
theorem unit_weights (x : Fin 40) (y : Fin 40) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Oak

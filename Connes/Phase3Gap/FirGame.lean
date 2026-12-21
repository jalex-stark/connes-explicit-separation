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
each slot, using at most 1 live slots for Alice and 1 for Bob. -/
namespace MIPStar.Connes.Phase3Gap.Fir
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
open Slim
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def rAList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2
]

def cBList : List J := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 2, 2, 2
]

def leftList : List (Option (Fin 65)) := [
  some 0, none, none, none, some 49, none, none, none, some 48, none,
  none, none, some 22, none, none, none, some 50, none, none, none,
  some 41, none, none, none, none, some 56, none, none, none, some 38,
  none, none, none, some 10, none, none, none, some 37, none, none,
  none, some 45, none, none, none, some 54, none, none, none, none,
  none, some 36, none, none, none, some 59, none, none, none, some 57,
  none, none, none, some 30, none, none, none, some 29, none, none,
  none, some 17, none, none, some 16, none, none, none, some 27, none,
  none, none, some 21, none, none, none, some 13, none, none, none,
  some 24, none, some 0, none, none, none, some 63, none, none, none,
  some 12, none, none, none, some 5, none, none, none, some 18, none,
  none, none, some 6, none, none, none, none, some 46, none, none,
  none, some 31, none, none, none, some 51, none, none, none, some 28,
  none, none, none, some 15, none, none, none, some 4, none, none,
  none, none, some 19, none, none, none, some 3, none, none, none,
  some 20, none, none, none, some 40, none, none, none, some 35, none,
  none, none, some 23, none, none, none, none, some 52, none, none,
  none, some 33, none, none, none, some 25, none, none, none, some 11,
  none, none, none, some 26, none, none, none, some 8, some 0, none,
  none, none, some 1, none, none, none, some 14, none, none, none,
  some 2, none, none, none, some 7, none, none, none, none, some 55,
  none, none, none, some 62, none, none, none, some 58, none, none,
  none, some 44, none, none, none, some 9, none, none, none, none,
  some 60, none, none, none, some 61, none, none, none, some 34, none,
  none, none, some 42, none, none, none, some 64, none, none, none,
  none, some 39, none, none, none, some 43, none, none, none, some 53,
  none, none, none, some 32, none, none, none, some 47
]

def rightList : List (Option (Fin 45)) := [
  some 0, none, none, none, some 38, none, none, none, some 19, none,
  none, none, some 23, none, none, none, some 41, none, none, none,
  some 13, none, none, none, none, none, some 3, none, none, none,
  some 39, none, none, none, some 33, none, none, none, some 32, none,
  none, none, some 6, none, none, none, some 14, none, none, some 17,
  none, none, none, some 36, none, none, none, some 27, none, none,
  none, some 34, none, none, none, some 15, none, none, none, none,
  none, some 10, none, none, none, some 40, none, none, none, some 29,
  none, none, none, some 37, none, none, none, some 2, some 1, none,
  none, none, some 16, none, none, none, some 20, none, none, none,
  some 35, none, none, none, some 5, none, none, none, none, some 31,
  none, none, none, some 42, none, none, none, some 11, none, none,
  none, some 43, none, none, none, some 30, none, none, none, none,
  some 24, none, none, none, some 4, none, none, none, some 18, none,
  none, none, some 12, none, none, none, some 25, none, none, none,
  none, some 7, none, none, none, some 44, none, none, none, some 9,
  none, none, none, some 21, none, none, none, some 26, some 22, none,
  none, none, none, some 28, none, none, none, none, some 8, none
]

def xList : List ℕ := [
  0, 192, 200, 146, 137, 104, 112, 204, 187, 225,
  33, 179, 100, 86, 196, 133, 74, 71, 108, 142,
  150, 82, 12, 162, 90, 175, 183, 78, 129, 67,
  63, 121, 263, 171, 238, 158, 51, 37, 29, 251,
  154, 20, 242, 255, 221, 41, 117, 267, 8, 4,
  16, 125, 167, 259, 45, 209, 25, 59, 217, 55,
  230, 234, 213, 96, 246
]

def yList : List ℕ := [
  0, 88, 87, 26, 134, 104, 42, 151, 178, 159,
  71, 117, 142, 20, 46, 65, 92, 49, 138, 8,
  96, 163, 168, 12, 130, 146, 167, 57, 173, 79,
  125, 109, 38, 34, 61, 100, 53, 83, 4, 30,
  75, 16, 113, 121, 155
]

def pass0List : List ℕ := [
  0, 0, 188, 92, 92, 0, 92, 188, 92, 188,
  188, 0, 92, 0, 92, 0, 0, 0, 92, 0,
  0, 188, 0, 0, 92, 92, 188, 0, 0, 188,
  0, 0, 92, 92, 0, 0, 0, 188, 0, 92,
  188, 0, 0, 0, 188
]

def placeA (k : ℕ) : Fin 67 × I :=
  (⟨k/4%67,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def placeB (k : ℕ) : Fin 45 × I :=
  (⟨k/4%45,Nat.mod_lt _ (by decide)⟩, ⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 67 45 65 45 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := [ 0, 23, 47 ].getD i.val 0
  repB j := [ 0, 22, 42 ].getD j.val 0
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

def shape : Shape 67 45 7 7 := ⟨codec 7 plan.left,codec 7 plan.right⟩

theorem first : shape.left.Safe plan.left := by unfold Codec.Safe; decide +kernel
theorem last : shape.right.Safe plan.right := by unfold Codec.Safe; decide +kernel

def small : CGame := game shape plan Single17x12.baseBoard
theorem unit_weights (x : Fin 67) (y : Fin 45) : small.toGame.w x y = 1 := uniform _ _ _ _ _

#print axioms layout
#print axioms first
#print axioms last
#print axioms unit_weights
end MIPStar.Connes.Phase3Gap.Fir

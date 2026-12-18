module

public import Connes.Tradeoff.SingleRect
public import Connes.BlockWing.SpanMain
public import Connes.SkewSwing

@[expose] public section
/-! A 13 × 16 question, 16 × 8 answer game wrapping `BlockWing.Span.smaller`
(49 × 61 questions, 4 × 2 answers, 185 edges) via 1-layer Mermin–Peres routing
with zero duplicate copies. Achieves `ω_qc = 1` and `ω_q ≤ 1 - 2^(-796)` at `Skew.no` (`r = 196`),
giving a Lean-verified point with only 8 Bob answers in the middle question band. -/
namespace MIPStar.Connes.Tradeoff.SingleWing
open Square Crown Pack BlockWing Tradeoff.SingleRect

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def rAList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0]
def cBList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0]

def leftList : List (Option (Fin 49)) :=
  [
    some 25,none,some 44,some 13,none,some 47,some 27,some 21,
    some 8,some 12,some 37,some 41,some 23,some 18,some 34,some 24,
    some 5,some 31,some 46,some 48,some 10,some 17,some 2,some 16,
    some 26,some 14,some 1,some 35,some 29,some 43,some 36,some 45,
    some 9,some 6,some 3,some 22,some 28,some 15,some 4,some 33,
    some 0,some 7,none,some 40,some 32,some 30,some 38,some 39,
    some 11,some 42,some 19,some 20
  ]

def rightList : List (Option (Fin 61)) :=
  [
    some 9,some 10,none,some 58,some 55,some 48,some 59,some 36,
    some 12,some 40,some 33,some 3,some 11,some 30,some 19,some 6,
    some 0,some 5,some 35,some 25,some 32,some 26,some 56,some 14,
    none,some 16,some 7,some 23,some 52,some 18,some 2,some 29,
    some 4,some 54,some 57,none,some 22,some 27,some 47,some 43,
    some 39,some 28,some 24,some 42,some 8,some 46,some 60,some 45,
    some 1,some 49,some 34,some 37,some 51,some 38,some 31,some 41,
    some 20,some 53,some 15,some 50,some 44,some 13,some 21,some 17
  ]

def xList : List ℕ :=
  [
    40,26,22,34,38,16,33,41,8,32,20,48,
    9,3,25,37,23,21,13,50,51,7,35,12,
    15,0,24,6,36,28,45,17,44,39,14,27,
    30,10,46,47,43,11,49,29,2,31,18,5,
    19
  ]

def yList : List ℕ :=
  [
    16,48,30,11,32,17,15,26,44,0,1,12,
    8,61,23,58,25,63,29,14,56,62,36,27,
    42,19,21,37,41,31,13,54,20,10,50,18,
    7,51,53,40,9,55,43,39,60,47,45,38,
    5,49,59,52,28,57,33,4,22,34,3,6,
    46
  ]

def toSlotA (k : ℕ) : SlotA 13 :=
  (⟨(k / 4) % 13, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def toSlotB (k : ℕ) : SlotB 16 :=
  (⟨(k / 4) % 16, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def plan : Plan 13 16 49 61 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := ⟨i.val, by omega⟩
  repB j := ⟨j.val, by omega⟩
  left u := leftList.getD (4 * u.1.val + u.2.val) none
  right v := rightList.getD (4 * v.1.val + v.2.val) none
  x i := toSlotA (xList.getD i.val 0)
  y j := toSlotB (yList.getD j.val 0)

theorem layout : plan.Valid BlockWing.Span.scheme :=
  plan.validate BlockWing.Span.scheme
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The explicit 13 × 16 question, 16 × 8 answer `CGame`. -/
def game : CGame := plan.cgame BlockWing.Span.scheme

theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) :
    Result game 13 16 ((Prism.cost r 30 8 84 + 15) * 2 + 8) := by
  obtain ⟨G, _, ⟨t⟩⟩ := Twine.solution
  have hsol : Sync.Solved Twine.Frame.table :=
    ⟨G, _, _, _, _, t.base.nontrivial, t.base.involution, t.base.central,
      Twine.Frame.magic t, Twine.Frame.fits t⟩
  exact close (p := plan) (s := BlockWing.Span.scheme) (f := BlockWing.Span.find) (u := 8)
    t.base.nontrivial t.base.central hsol BlockWing.Span.paired
    BlockWing.Span.honest Twine.Pins.valid (by decide) layout
    BlockWing.Span.good (BlockWing.Span.obstruction h)

/-- Closed explicit separation at `r = 196` (`Skew.no`):
13 × 16 questions, 16 × 8 answers, `ω_qc = 1`, `ω_q ≤ 1 - 2^(-796)`. -/
theorem closed : Result game 13 16 796 := by
  have h := at_threshold (r := 196) Skew.no
  rw [show (Prism.cost 196 30 8 84 + 15) * 2 + 8 = 796 by decide] at h
  exact h

#print axioms layout
#print axioms closed
end MIPStar.Connes.Tradeoff.SingleWing

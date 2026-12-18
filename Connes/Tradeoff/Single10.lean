module

public import Connes.Tradeoff.Single
public import Connes.Tradeoff.Saber39x40
public import Connes.SkewSwing

@[expose] public section
/-! A 10 × 10 question, 16 × 16 answer game wrapping Saber39x40 (39 × 40) via 1-layer MP. -/
namespace MIPStar.Connes.Tradeoff.Single10
open Square Crown Tradeoff.Single

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def rAList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0]
def cBList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0]

def leftList : List (Option (Fin 39)) :=
  [
    some 0,some 4,some 15,some 26,some 0,some 37,some 12,some 13,
    some 1,some 8,some 11,some 33,some 21,some 25,some 20,some 38,
    some 32,some 19,some 23,some 18,some 9,some 7,some 36,some 27,
    some 2,some 35,some 3,some 30,some 29,some 10,some 34,some 24,
    some 5,some 22,some 31,some 14,some 28,some 17,some 6,some 16
  ]

def rightList : List (Option (Fin 40)) :=
  [
    some 6,some 13,some 16,some 34,some 1,some 18,some 4,some 35,
    some 15,some 10,some 5,some 30,some 3,some 27,some 25,some 37,
    some 0,some 24,some 7,some 33,some 8,some 21,some 17,some 38,
    some 2,some 29,some 26,some 32,some 14,some 11,some 20,some 36,
    some 9,some 19,some 23,some 39,some 12,some 22,some 28,some 31
  ]

def xList : List ℕ :=
  [
    0,8,24,26,1,32,38,21,9,20,29,10,
    6,7,35,2,39,37,19,17,14,12,33,18,
    31,13,3,23,36,28,27,34,16,11,30,25,
    22,5,15
  ]

def yList : List ℕ :=
  [
    16,4,24,12,6,10,0,18,20,32,9,29,
    36,1,28,8,2,22,5,33,30,21,37,34,
    17,14,26,13,38,25,11,39,27,19,3,7,
    31,15,23,35
  ]

def pass0List : List ℕ :=
  [
    0,0,0,0,4,4,0,4,0,0,0,0,
    0,0,0,0,4,4,0,0,4,0,0,4,
    0,4,4,0,4,0,0,0,0,0,0,0,
    0,0,0,0
  ]

def toSlotA (k : ℕ) : SlotA 10 :=
  (⟨(k / 4) % 10, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def toSlotB (k : ℕ) : SlotB 10 :=
  (⟨(k / 4) % 10, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def plan : Plan 10 10 39 40 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA i := ⟨i.val, by omega⟩
  repB j := ⟨j.val, by omega⟩
  left u := leftList.getD (4 * u.1.val + u.2.val) none
  right v := rightList.getD (4 * v.1.val + v.2.val) none
  x i := toSlotA (xList.getD i.val 0)
  y j := toSlotB (yList.getD j.val 0)
  pass i j := toSlotA (if i.val = 0 then pass0List.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := ⟨0, by decide⟩
  tag1 _ := ⟨1, by decide⟩

theorem layout : plan.Valid Saber39x40.board :=
  plan.validate Saber39x40.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The explicit 10 × 10 question, 16 × 16 answer `CGame`. -/
def game : CGame := plan.cgame Saber39x40.board

/-- Generic threshold bound from rectangular witness exclusion at `2^(-r)`. -/
theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) :
    Result game 10 10 (2 * r + 199) := by
  obtain ⟨G, _, ⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  have hr := close (p := plan) (c := Saber39x40.board) (w := 7)
    v.base.nontrivial v.base.central hg (by decide) layout Saber39x40.forces h
  rw [show Single.bits r 59 7 = 2 * r + 199 by
    unfold Single.bits Single.budget; omega] at hr
  exact hr

/-- Closed explicit separation at `r = 196` (`Skew.no`):
10 × 10 questions, 16 × 16 answers, `ω_qc = 1`, `ω_q ≤ 1 - 2^(-591)`. -/
theorem closed : Result game 10 10 591 := by
  have h := at_threshold (r := 196) Skew.no
  rw [show 2 * 196 + 199 = 591 by decide] at h
  exact h

#print axioms layout
#print axioms closed
end MIPStar.Connes.Tradeoff.Single10

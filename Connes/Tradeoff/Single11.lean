module

public import Connes.Tradeoff.Single
public import Connes.SkewSwing

@[expose] public section
/-! An 11 × 11 question, 16 × 16 answer game wrapping Weft.Equal.board (41 × 41) via 1-layer MP. Gap 2^-541 beats Shard (2^-570) by 29 bits and Saber.Balance (2^-554) by 13 bits. -/
namespace MIPStar.Connes.Tradeoff.Single11
open Square Crown Tradeoff.Single

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def rAList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]
def cBList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]

def leftList : List (Option (Fin 41)) :=
  [
    some 0,some 25,some 18,some 36,some 0,some 12,some 24,some 5,
    some 3,some 38,some 6,some 34,some 16,some 19,some 29,some 32,
    some 14,some 8,none,some 11,some 9,some 39,some 10,some 23,
    some 33,some 7,some 37,some 21,some 2,some 28,some 15,some 35,
    some 20,some 13,some 4,some 27,some 1,some 26,some 17,none,
    some 22,some 40,some 31,some 30
  ]

def rightList : List (Option (Fin 41)) :=
  [
    some 12,some 26,some 23,some 32,some 21,some 5,some 7,some 39,
    some 2,some 18,some 28,some 35,some 20,some 9,some 15,some 37,
    some 14,some 22,some 25,some 31,some 16,some 30,some 8,none,
    some 1,some 17,some 29,some 38,some 24,some 11,some 3,none,
    some 10,some 33,some 19,some 34,some 27,none,some 4,some 36,
    some 0,some 6,some 13,some 40
  ]

def xList : List ℕ :=
  [
    0,36,28,8,34,7,10,25,17,20,22,19,
    5,33,16,30,12,38,2,13,32,27,40,23,
    6,1,37,35,29,14,43,42,15,24,11,31,
    3,26,9,21,41
  ]

def yList : List ℕ :=
  [
    40,24,8,30,38,5,41,6,22,13,32,29,
    0,42,16,14,20,25,9,34,12,4,17,2,
    28,18,1,36,10,26,21,19,3,33,35,11,
    39,15,27,7,43
  ]

def pass0List : List ℕ :=
  [
    0,0,0,4,4,0,0,4,4,0,0,0,
    0,4,0,4,0,0,0,4,0,0,0,4,
    0,4,0,0,4,4,0,0,0,0,0,0,
    0,0,0,0,0
  ]

def toSlotA (k : ℕ) : SlotA 11 :=
  (⟨(k / 4) % 11, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def toSlotB (k : ℕ) : SlotB 11 :=
  (⟨(k / 4) % 11, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def plan : Plan 11 11 41 41 where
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

theorem layout : plan.Valid Weft.Equal.board :=
  plan.validate Weft.Equal.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The explicit 11 × 11 question, 16 × 16 answer `CGame`. -/
def game : CGame := plan.cgame Weft.Equal.board

/-- Generic threshold bound from rectangular witness exclusion at `2^(-r)`. -/
theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) :
    Result game 11 11 (2 * r + 149) := by
  obtain ⟨G, _, ⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  have hr := close (p := plan) (c := Weft.Equal.board) (w := 7)
    v.base.nontrivial v.base.central hg (by decide) layout Weft.Equal.forces h
  rw [show Single.bits r 34 7 = 2 * r + 149 by
    unfold Single.bits Single.budget; omega] at hr
  exact hr

/-- Closed explicit separation at `r = 196` (`Skew.no`):
11 × 11 questions, 16 × 16 answers, `ω_qc = 1`, `ω_q ≤ 1 - 2^(-541)`. -/
theorem closed : Result game 11 11 541 := by
  have h := at_threshold (r := 196) Skew.no
  rw [show 2 * 196 + 149 = 541 by decide] at h
  exact h

#print axioms layout
#print axioms closed
end MIPStar.Connes.Tradeoff.Single11

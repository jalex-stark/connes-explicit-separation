module

public import Connes.SaberBoard
public import Connes.ShardComplete
public import Connes.ShardBorrow
public import Connes.SkewSwing

@[expose] public section
/-! A 3 × 3 question, 58 × 55 answer game wrapping `Saber.Balance.board` (40 × 39)
via two-layer Mermin–Peres routing with single-bit row-0 copies (`Shard`).
Strictly beats `Shard.Borrow.small` (58 × 58) on Bob's alphabet, total Q·A, and table size. -/
namespace MIPStar.Connes.Tradeoff.Shard55
open Square Double Shard
open Double (atSlot code Plan)

set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

def leftList : List (Option (Fin 40)) :=
  [
    some 32,some 4,none,some 37,some 31,some 3,some 28,some 19,
    some 13,some 24,some 39,some 16,some 27,none,some 33,some 15,
    some 21,some 9,some 20,some 10,some 30,some 0,some 25,some 0,
    some 18,some 1,some 8,some 38,some 0,some 7,some 11,some 23,
    some 0,some 5,some 14,some 0,some 17,some 12,some 26,some 0,
    some 6,some 2,some 36,some 35,some 22,some 34,some 0,some 29
  ]

def rightList : List (Option (Fin 39 ⊕ Fin 40)) :=
  [
    none,some (.inl 19),some (.inl 32),some (.inl 38),some (.inl 15),some (.inl 30),
    some (.inl 31),some (.inl 2),none,some (.inl 3),some (.inl 20),none,
    some (.inl 11),some (.inl 10),some (.inl 12),some (.inl 35),none,some (.inl 28),
    some (.inl 1),some (.inl 27),some (.inl 13),some (.inl 8),some (.inl 7),some (.inl 29),
    none,some (.inl 14),some (.inl 22),some (.inl 37),some (.inl 25),none,
    some (.inl 5),some (.inl 23),some (.inl 16),some (.inl 36),none,none,
    some (.inl 9),some (.inl 6),some (.inl 26),none,some (.inl 18),some (.inl 34),
    some (.inl 21),some (.inl 24),some (.inl 0),some (.inl 33),some (.inl 4),some (.inl 17)
  ]

def firstList : List ℕ :=
  [
    35,25,41,5,1,33,40,29,26,17,19,30,
    37,8,34,15,11,36,24,7,18,16,44,31,
    9,22,38,12,6,47,20,4,0,14,45,43,
    42,3,27,10
  ]

def lastList : List ℕ :=
  [
    44,18,7,9,46,30,37,22,21,36,13,12,
    14,20,25,4,32,47,40,1,10,42,26,31,
    43,28,38,19,17,23,5,6,2,45,41,15,
    33,27,3
  ]

def copyList : List ℕ :=
  [
    21,35,46,23,23,35,35,23,23,21,35,28,
    35,28,39,28,28,39,28,35,46,35,46,32,
    32,32,35,32,35,35,35,35,35,35,35,35,
    35,35,35
  ]

def partList : List (Option J) :=
  [
    none,none,none,none,none,none,none,none,none,none,
    none,none,none,none,none,none,none,none,none,none,
    none,some 0,none,some 0,none,none,none,none,some 1,none,
    none,none,some 2,none,none,none,none,none,none,some 1,
    none,none,none,none,none,none,some 2,none
  ]

def linkList : List ℕ :=
  [
    0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,30,0,30,
    0,0,0,0,13,0,0,0,38,0,0,0,
    0,0,0,13,0,0,0,0,0,0,38,0
  ]

def plan : Plan 40 39 where
  left u := leftList.getD (code u) none
  right v := rightList.getD (code v) none
  x i := atSlot (firstList.getD i.val 0)
  y j := atSlot (lastList.getD j.val 0)
  pass i j := atSlot (if i = 0 then copyList.getD j.val 0 else firstList.getD i.val 0)
  mirror _ := atSlot 0

def sheet : Sheet 40 39 where
  p := plan
  part u := partList.getD (code u) none
  tag u := atSlot (linkList.getD (code u) 0)
  bit u j := match partList.getD (code u) none with
    | some 1 => if Win.sign j 0 then 0 else 1
    | _ => clip (some 0) j

theorem layout : sheet.Valid Borrow.w Saber.Balance.board :=
  sheet.validate Borrow.w Saber.Balance.board
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem left_size : sheet.fits 58 := by decide +kernel
theorem right_size : Double.fits sheet.p.right 55 := by decide +kernel

/-- The explicit 3 × 3 question, 58 × 55 answer `CGame`. -/
def small := Shard.game Borrow.w sheet Saber.Balance.board 58 55

/-- Perfect commuting value `ω_qc(small) = 1`. -/
theorem wins : small.coValue = 1 := by
  obtain ⟨G, _, ⟨v⟩⟩ := BlockBias.Saber.solution
  have h := Double.transfer Saber.Balance.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Shard.co (w := Borrow.w) left_size right_size v.base.nontrivial v.base.central h

/-- Generic threshold reduction from rectangular witness exclusion at `2^(-r)`. -/
theorem at_threshold {r : ℕ} (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 58 55 (2 * r + 228) := by
  rw [show 2 * r + 228 = Double.bits r 59 by unfold Double.bits Double.budget; omega]
  exact Shard.result (w := Borrow.w) (s := sheet) (c := Saber.Balance.board) wins
    (Shard.finite Borrow.centers layout Saber.Balance.forces h)

/-- Closed explicit separation: 3 × 3 questions, 58 × 55 answers, `ω_qc = 1`,
`ω_q ≤ 1 - 2^(-620)`, and minimality of 3 × 3 questions. -/
theorem closed : Duo.Result small 58 55 620 := by
  have h := at_threshold (r := 196) Skew.no
  rw [show 2 * 196 + 228 = 620 by decide] at h
  exact h

#print axioms wins
#print axioms closed
end MIPStar.Connes.Tradeoff.Shard55

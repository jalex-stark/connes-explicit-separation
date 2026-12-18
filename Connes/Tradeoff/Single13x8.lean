module

public import Connes.Tradeoff.Single
public import Connes.SaberSeal
public import Connes.SkewSwing

@[expose] public section
namespace MIPStar.Connes.Tradeoff.Single13x8
def layout0 : Weft.Layout 50 50 0 := ⟨id, fun i => Fin.elim0 i, Sum.inl⟩
theorem valid0 : layout0.Valid Saber.table := ⟨fun _ => rfl, fun i => Fin.elim0 i⟩
def baseBoard : Weft.Play 50 29 := layout0.board Saber.table
theorem baseForces : Weft.Forces baseBoard 53 := by
  intro d k r T ε u ht he
  let u' : Square.Trial Saber.table T ε :=
    ⟨u.P, u.Q, u.pos, fun x y hy a b bad => by
      have hy' : y ∈ baseBoard.choices x := by
        simpa [baseBoard, Weft.Layout.board, Weft.Layout.choices, layout0] using hy
      have hb : baseBoard.check x y a b = false := by
        have h1 := layout0.compare Saber.table x y hy a b
        exact h1.trans bad
      exact u.test x y hy' a b hb⟩
  exact BlockBias.read_at u' Saber.canRead (by norm_num) ht he
end MIPStar.Connes.Tradeoff.Single13x8

/-! A 13 × 8 question, 16 × 16 answer game wrapping Saber.Direct (50 × 29) via 1-layer MP (only 8 Bob questions!). -/
namespace MIPStar.Connes.Tradeoff.Single13x8
open Square Crown Tradeoff.Single

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def rAList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0]
def cBList : List J := [0, 1, 2, 0, 1, 2, 0, 1]

def leftList : List (Option (Fin 50)) :=
  [
    some 0,some 19,some 45,some 42,some 0,some 10,some 46,some 38,
    some 0,some 49,some 40,some 32,some 18,some 3,some 36,some 23,
    some 8,some 41,some 21,some 30,some 29,some 11,some 34,some 26,
    some 20,some 31,some 33,some 6,some 2,some 43,some 5,some 47,
    some 14,some 39,some 9,some 22,some 25,some 37,some 48,some 35,
    some 1,some 7,some 16,some 24,some 17,some 13,some 44,some 27,
    some 28,some 4,some 15,some 12
  ]

def rightList : List (Option (Fin 29)) :=
  [
    some 19,some 18,some 23,some 20,some 4,some 9,some 2,some 25,
    some 5,some 16,some 24,none,some 0,some 21,some 7,some 11,
    some 1,some 28,some 6,some 15,some 8,some 22,some 27,none,
    some 3,some 14,some 12,some 10,some 13,some 26,some 17,none
  ]

def xList : List ℕ :=
  [
    0,40,28,13,49,30,27,41,16,34,5,21,
    51,45,32,50,42,44,12,1,24,18,35,15,
    43,36,23,47,48,20,19,25,11,26,22,39,
    14,37,7,33,10,17,3,29,46,2,6,31,
    38,9
  ]

def yList : List ℕ :=
  [
    12,16,6,24,4,8,18,14,20,5,27,15,
    26,28,25,19,9,30,1,0,3,13,21,2,
    10,7,29,22,17
  ]

def pass0List : List ℕ :=
  [
    0,0,4,0,0,0,4,4,0,0,8,8,
    4,0,0,8,0,4,0,0,8,0,0,4,
    4,8,0,4,0
  ]

def toSlotA (k : ℕ) : SlotA 13 :=
  (⟨(k / 4) % 13, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def toSlotB (k : ℕ) : SlotB 8 :=
  (⟨(k / 4) % 8, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def plan : Plan 13 8 50 29 where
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

theorem layout : plan.Valid baseBoard :=
  plan.validate baseBoard
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The explicit 13 × 8 question, 16 × 16 answer `CGame`. -/
def game : CGame := plan.cgame baseBoard

/-- Generic threshold bound from rectangular witness exclusion at `2^(-r)`. -/
theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) :
    Result game 13 8 (2 * r + 187) := by
  obtain ⟨G, _, ⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer valid0 v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  have hr := close (p := plan) (c := baseBoard) (w := 7)
    v.base.nontrivial v.base.central hg (by decide) layout baseForces h
  rw [show Single.bits r 53 7 = 2 * r + 187 by
    unfold Single.bits Single.budget; omega] at hr
  exact hr

/-- Closed explicit separation at `r = 196` (`Skew.no`):
13 × 8 questions, 16 × 16 answers, `ω_qc = 1`, `ω_q ≤ 1 - 2^(-579)`. -/
theorem closed : Result game 13 8 579 := by
  have h := at_threshold (r := 196) Skew.no
  rw [show 2 * 196 + 187 = 579 by decide] at h
  exact h

#print axioms layout
#print axioms closed
end MIPStar.Connes.Tradeoff.Single13x8

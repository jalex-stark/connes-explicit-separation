module

public import Connes.Tradeoff.Single
public import Connes.Fold65Cycles
public import Connes.Fold65Perfect
public import Connes.SkewSwing

@[expose] public section
/-! A 17 × 12 question, 16 × 16 answer game wrapping `Fold65.table` (65 × 45, `CanRead 512`)
via 1-layer Mermin–Peres routing with 3 row-0 copies (67/68 Alice slots, 45/48 Bob slots).
Achieves gap `2^(-492)` — 78 bits better than `Shard` (`2^(-570)`), 62 bits better than
`Saber.Balance` (`2^(-554)`), and 12 bits better than `Weft.Equal` (`2^(-504)`). -/
namespace MIPStar.Connes.Tradeoff.Single17x12
open Square Crown Tradeoff.Single

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def layout0 : Weft.Layout 65 65 0 := ⟨id, fun i => Fin.elim0 i, Sum.inl⟩
theorem valid0 : layout0.Valid Fold65.table := ⟨fun _ => rfl, fun i => Fin.elim0 i⟩
def baseBoard : Weft.Play 65 45 := layout0.board Fold65.table

theorem baseForces : Weft.Forces baseBoard 9 := by
  intro d k r T ε u ht he
  let u' : Square.Trial Fold65.table T ε :=
    ⟨u.P, u.Q, u.pos, fun x y hy a b bad => by
      have hy' : y ∈ baseBoard.choices x := by
        simpa [baseBoard, Weft.Layout.board, Weft.Layout.choices, layout0] using hy
      have hb : baseBoard.check x y a b = false :=
        (layout0.compare Fold65.table x y hy a b).trans bad
      exact u.test x y hy' a b hb⟩
  have h256 : 256 * ε ≤ 1 := by
    have h1 : 256 * ε ≤ (2 : ℝ) ^ 8 * tiny (r + (9 + 13)) := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    exact h1.trans ((tiny_mul (k := 0) (by omega)).trans (tiny_one 0))
  have hg : 8192 * (((512 : ℕ) : ℝ) * ε) ≤ tiny r := by
    rw [show (8192 : ℝ) * (((512 : ℕ) : ℝ) * ε) = (2 : ℝ) ^ 22 * ε by norm_num; ring]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))
  exact u'.witness Fold65.canRead ht h256 (tiny_pos r).le hg

def rAList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]
def cBList : List J := [0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0]

def leftList : List (Option (Fin 65)) :=
  [
    some 0,some 56,none,some 36,some 0,some 46,some 19,some 52,
    some 0,some 55,some 60,some 39,some 49,some 38,some 16,some 59,
    some 63,some 31,some 3,some 33,some 1,some 62,some 61,some 43,
    some 48,some 10,some 27,some 57,some 12,some 51,some 20,some 25,
    some 14,some 58,some 34,some 53,some 22,some 37,some 21,some 30,
    some 5,some 28,some 40,some 11,some 2,some 44,some 42,some 32,
    some 50,some 45,some 13,some 29,some 18,some 15,some 35,some 26,
    some 7,some 9,some 64,some 47,some 41,some 54,some 24,some 17,
    some 6,some 4,some 23,some 8
  ]

def rightList : List (Option (Fin 45)) :=
  [
    some 0,some 17,some 3,some 10,some 1,some 31,some 24,some 7,
    some 22,some 28,some 8,none,some 38,some 36,some 39,none,
    some 16,some 42,some 4,some 44,some 19,some 27,some 33,some 40,
    some 20,some 11,some 18,some 9,some 23,none,some 32,some 29,
    some 35,some 43,some 12,some 21,some 41,some 34,some 6,some 37,
    some 5,some 30,some 25,some 26,some 13,some 15,some 14,some 2
  ]

def xList : List ℕ :=
  [
    0,20,44,18,65,40,64,56,67,57,25,43,
    28,50,32,53,14,63,52,6,30,38,36,66,
    62,31,55,26,41,51,39,17,47,19,34,54,
    3,37,13,11,42,60,46,23,45,49,5,59,
    24,12,48,29,7,35,61,9,1,27,33,15,
    10,22,21,16,58
  ]

def yList : List ℕ :=
  [
    0,4,47,2,18,40,38,7,10,27,3,25,
    34,44,46,45,16,1,26,20,24,35,8,28,
    6,42,43,21,9,31,41,5,30,22,37,32,
    13,39,12,14,23,36,17,33,19
  ]

def pass0List : List ℕ :=
  [
    0,0,8,4,4,0,4,8,4,8,8,0,
    4,0,4,0,0,0,4,0,0,8,0,0,
    4,4,8,0,0,8,0,0,4,4,0,0,
    0,8,0,4,8,0,0,0,8
  ]

def toSlotA (k : ℕ) : SlotA 17 :=
  (⟨(k / 4) % 17, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def toSlotB (k : ℕ) : SlotB 12 :=
  (⟨(k / 4) % 12, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def plan : Plan 17 12 65 45 where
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

/-- The explicit 17 × 12 question, 16 × 16 answer `CGame`. -/
def game : CGame := plan.cgame baseBoard

theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) :
    Result game 17 12 (2 * r + 100) := by
  obtain ⟨G, _, ⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  have hr := close (p := plan) (c := baseBoard) (w := 8)
    v.nontrivial v.central hg (by decide) layout baseForces h
  rw [show Single.bits r 9 8 = 2 * r + 100 by
    unfold Single.bits Single.budget; omega] at hr
  exact hr

/-- Closed explicit separation at `r = 196` (`Skew.no`):
17 × 12 questions, 16 × 16 answers, `ω_qc = 1`, `ω_q ≤ 1 - 2^(-492)`. -/
theorem closed : Result game 17 12 492 := by
  have h := at_threshold (r := 196) Skew.no
  rw [show 2 * 196 + 100 = 492 by decide] at h
  exact h

#print axioms layout
#print axioms closed
end MIPStar.Connes.Tradeoff.Single17x12

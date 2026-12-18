import scratch.tradeoff.Single
import scratch.connes.Braid.FrameCycles
import scratch.connes.Braid.FramePerfect
import scratch.connes.Weft.Exact
import scratch.connes.SkewSwing

/-! A 14 × 8 question, 16 × 16 answer game wrapping `Braid.Frame.table` (51 × 31, `Forces 28`)
via 1-layer Mermin–Peres routing. Achieves only 8 Bob questions and gap `2^(-529)` —
41 bits better than `Shard` (`2^(-570)`), 25 bits better than `Saber.Balance` (`2^(-554)`),
and 13 bits better than `Saber.Direct` (`2^(-542)`). -/
namespace MIPStar.Connes.Tradeoff.Single14x8
open Square Crown Tradeoff.Single

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def layout0 : Weft.Layout 51 51 0 := ⟨id, fun i => Fin.elim0 i, Sum.inl⟩
theorem valid0 : layout0.Valid Braid.Frame.table := ⟨fun _ => rfl, fun i => Fin.elim0 i⟩
def baseBoard : Weft.Play 51 31 := layout0.board Braid.Frame.table

theorem baseForces : Weft.Forces baseBoard 28 := by
  intro d k r T ε u ht he
  let u' : Square.Trial Braid.Frame.table T ε :=
    ⟨u.P, u.Q, u.pos, fun x y hy a b bad => by
      have hy' : y ∈ baseBoard.choices x := by
        simpa [baseBoard, Weft.Layout.board, Weft.Layout.choices, layout0] using hy
      have hb : baseBoard.check x y a b = false :=
        (layout0.compare Braid.Frame.table x y hy a b).trans bad
      exact u.test x y hy' a b hb⟩
  exact Arch.read_at u' Braid.Frame.canRead (by norm_num) ht he

def rAList : List J := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]
def cBList : List J := [0, 1, 2, 0, 1, 0, 1, 0]

def leftList : List (Option (Fin 51)) :=
  [
    some 0,some 36,some 28,some 15,some 0,some 42,some 35,some 31,
    some 0,some 10,some 27,some 49,some 3,none,some 21,some 38,
    some 1,some 7,some 47,some 33,some 40,some 19,some 14,some 18,
    some 29,some 23,some 41,none,some 32,some 44,some 8,some 24,
    some 17,some 11,some 6,some 48,some 20,some 25,some 13,some 43,
    some 5,some 26,some 12,some 22,some 9,none,some 39,some 50,
    some 16,some 37,some 34,some 45,some 2,some 4,some 46,some 30
  ]

def rightList : List (Option (Fin 31)) :=
  [
    some 1,some 28,some 12,some 15,some 0,some 3,some 20,some 5,
    some 17,some 18,some 22,none,some 23,some 27,some 10,some 30,
    some 4,some 25,some 29,some 24,some 21,some 6,some 2,some 19,
    some 14,some 8,some 11,some 26,some 9,some 13,some 16,some 7
  ]

def xList : List ℕ :=
  [
    0,16,52,12,53,40,34,17,30,44,9,33,
    42,38,22,3,48,32,23,21,36,14,43,25,
    31,37,41,10,2,24,55,7,28,19,50,6,
    1,49,15,46,20,26,5,39,29,51,54,18,
    35,11,47
  ]

def yList : List ℕ :=
  [
    4,0,22,5,16,7,21,31,25,28,14,26,
    2,29,24,3,30,8,9,23,6,20,10,12,
    19,17,27,13,1,18,15
  ]

def pass0List : List ℕ :=
  [
    0,0,4,0,0,8,0,8,0,0,4,4,
    4,0,0,8,4,0,0,8,4,0,4,0,
    8,0,8,0,0,4,8
  ]

def toSlotA (k : ℕ) : SlotA 14 :=
  (⟨(k / 4) % 14, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def toSlotB (k : ℕ) : SlotB 8 :=
  (⟨(k / 4) % 8, Nat.mod_lt _ (by decide)⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

def plan : Plan 14 8 51 31 where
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

/-- The explicit 14 × 8 question, 16 × 16 answer `CGame`. -/
def game : CGame := plan.cgame baseBoard

theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) :
    Result game 14 8 (2 * r + 137) := by
  obtain ⟨G, _, ⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer valid0 v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  have hr := close (p := plan) (c := baseBoard) (w := 7)
    v.base.nontrivial v.base.central hg (by decide) layout baseForces h
  rw [show Single.bits r 28 7 = 2 * r + 137 by
    unfold Single.bits Single.budget; omega] at hr
  exact hr

/-- Closed explicit separation at `r = 196` (`Skew.no`):
14 × 8 questions, 16 × 16 answers, `ω_qc = 1`, `ω_q ≤ 1 - 2^(-529)`. -/
theorem closed : Result game 14 8 529 := by
  have h := at_threshold (r := 196) Skew.no
  rw [show 2 * 196 + 137 = 529 by decide] at h
  exact h

#print axioms layout
#print axioms closed
end MIPStar.Connes.Tradeoff.Single14x8

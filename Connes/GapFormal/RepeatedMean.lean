import Connes.GapFormal.ResidualPrice

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Repeated mean
sandwiching, including the empty word. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (j : ℕ) (X Y : Op ι)

/-- Iterate the mean measurement channel for a word of length j (eq:wordtransfer). -/
def repeatL := (L S)^[j] X

/-- Peel the outer step of an iterate (eq:wordtransfer). -/
lemma next : repeatL S (j+1) X = L S (repeatL S j X) :=
  Function.iterate_succ_apply' _ _ _

/-- Peel the inner step of an iterate (eq:wordtransfer). -/
lemma prev : repeatL S (j+1) X = repeatL S j (L S X) :=
  Function.iterate_succ_apply _ _ _

/-- The empty word leaves the input unchanged (eq:wordtransfer). -/
lemma rep_zero : repeatL S 0 X = X := rfl

/-- Repeated measurement preserves sums (eq:wordtransfer). -/
lemma rep_add : repeatL S j (X+Y) = repeatL S j X+repeatL S j Y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [next,next,next,ih,L_add]

/-- Repeated measurement preserves differences (eq:wordtransfer). -/
lemma rep_sub : repeatL S j (X-Y) = repeatL S j X-repeatL S j Y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [next,next,next,ih,L_sub]

/-- Transfer the entire iterate across the trace pairing (eq:wordtransfer). -/
lemma rep_trace : tr (repeatL S j X * Y) = tr (X * repeatL S j Y) := by
  induction j generalizing Y with
  | zero => rfl
  | succ j ih => rw [next,L_trace,ih,prev]

/-- Repeated measurement preserves positivity (eq:wordtransfer). -/
lemma rep_pos (h : 0 ≤ X) : 0 ≤ repeatL S j X := by
  induction j with
  | zero => exact h
  | succ j ih => rw [next]; exact L_pos S _ ih

/-- Repeated measurement preserves order (eq:wordtransfer). -/
lemma rep_mono {X Y : Op ι} (h : X ≤ Y) : repeatL S j X ≤ repeatL S j Y := by
  induction j with
  | zero => exact h
  | succ j ih => rw [next,next]; exact L_mono S ih

/-- An iterate sends the identity below itself (eq:wordtransfer). -/
lemma rep_le : repeatL S j 1 ≤ 1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [next]; exact (L_mono S ih).trans (L_upper _)

#print axioms rep_trace
#print axioms rep_le
end Grove
end MIPStar.GapFormal.ScalePrice

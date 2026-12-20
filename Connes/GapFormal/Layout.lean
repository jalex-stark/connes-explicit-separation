import Connes.GapFormal.AffinePower
import Connes.GapFormal.ClosedScore

/-! schedules.tex, sec:schedules. Slots, prefix capacities and role charges for all three binary
rows. The optional fourth prompt uses H = Unit in a closed trial and Empty at the end. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgePath
open scoped Classical
set_option maxHeartbeats 2000000

/-- First two rows, optional fourth row, and one row per special label (sec:schedules). -/
abbrev Row (H L : Type) := (Bool ⊕ H) ⊕ L
/-- Column 3, optional column 4, and the two ordinary two-bit columns (sec:schedules). -/
abbrev Col (H : Type) := (Unit ⊕ H) ⊕ Bool

variable {H L : Type}
/-- First ordinary row (sec:schedules). -/
abbrev r1 : Row H L := .inl (.inl false)
/-- Second ordinary row (sec:schedules). -/
abbrev r2 : Row H L := .inl (.inl true)
/-- Row carrying the selected character label (sec:schedules). -/
abbrev r3 (l : L) : Row H L := .inr l
/-- Optional row for an auxiliary comparison (sec:schedules). -/
abbrev r4 (i : H) : Row H L := .inl (.inr i)
/-- First ordinary column (sec:schedules). -/
abbrev c1 : Col H := .inr false
/-- Second ordinary column (sec:schedules). -/
abbrev c2 : Col H := .inr true
/-- Column with the short prefix (sec:schedules). -/
abbrev c3 : Col H := .inl (.inl ())
/-- Optional column for an auxiliary comparison (sec:schedules). -/
abbrev c4 (i : H) : Col H := .inl (.inr i)

/-- Identify the square inside the larger prompt alphabets (sec:schedules). -/
def roles (H L : Type) : Roles (Row H L) (Col H) L :=
  ⟨r1,r2,r3,c1,c2,c3⟩

/-- Two concrete codes with the paper's row and column depths (sec:schedules). -/
structure Layout (H : Type) (K b h j r t u : ℕ) where
  rows : Side (Row H (Labels K)) b h r (depth t r)
  cols : Side (Col H) b j 2 (depth u 2)

variable {K b h j r t u : ℕ}

/-- Integer constraints sufficient to allocate both codes (sec:schedules). -/
theorem layout_exists [Fintype H] [NeZero K]
    (ht : t ≤ r) (hu : u ≤ 2) (hg : h < b) (hf : r ≤ b-h) (hr : r ≤ h)
    (hj : j < b) (hjf : 2 ≤ b-j) (hjr : 2 ≤ j)
    (ho : 2 + Fintype.card H ≤ 2^t)
    (hw : 4*K ≤ (2^t-(2+Fintype.card H))*2^(r-t))
    (hp : 1 + Fintype.card H ≤ 2^u)
    (hq : 2 ≤ (2^u-(1+Fintype.card H))*2^(2-u)) :
    Nonempty (Layout H K b h j r t u) := by
  have h₁ : Fintype.card (Bool ⊕ H) = 2+Fintype.card H := by simp
  have h₂ : Fintype.card (Unit ⊕ H) = 1+Fintype.card H := by simp
  obtain ⟨P⟩ := prefix_exists (O:=Bool ⊕ H) (F:=Labels K) ht (h₁.trans_le ho)
    (by rw [labels_card,h₁]; exact hw)
  obtain ⟨Q⟩ := prefix_exists (O:=Unit ⊕ H) (F:=Bool) hu (h₂.trans_le hp)
    (by rw [Fintype.card_bool,h₂]; exact hq)
  exact ⟨⟨makeSide P hg hf hr ht,makeSide Q hj hjf hjr hu⟩⟩

/-- Prices for the nine ordinary character comparisons (sec:schedules). -/
theorem fit (H L : Type) (b h j r t u : ℕ) :
    Fits (roles H L) (Rates.bits b b h j r 2 t u)
      (Side.coeff b h (depth t r)) (Side.coeff b j (depth u 2))
      (Side.joint b b h j r 2 (depth t r) (depth u 2)) := by
  constructor <;> intros <;> rfl

/-- In the closed case even the hybrid column has depth two (sec:schedules). -/
theorem fit_closed (L : Type) (b h j r t : ℕ) :
    ClosedFits (roles Unit L) (r4 ()) (c4 ()) (Rates.bits b b h j r 2 t 2)
      (Side.coeff b h (depth t r)) (Side.coeff b j (depth 2 2))
      (Side.joint b b h j r 2 (depth t r) (depth 2 2)) :=
  ⟨fit _ _ _ _ _ _ _ _,le_rfl,le_rfl,le_rfl⟩

/-- All binary encodings used in the direct schedule (sec:schedules). -/
theorem layouts :
    Nonempty (Layout Unit 3000 66 34 33 14 5 2) ∧
    Nonempty (Layout Unit 160 59 30 29 10 3 2) ∧
    Nonempty (Layout Empty 96 31 16 14 9 3 1) := by
  refine ⟨?_,?_,?_⟩ <;> apply layout_exists <;> norm_num

#print axioms layout_exists
#print axioms fit
#print axioms fit_closed
#print axioms layouts
end MIPStar.GapFormal.Affine

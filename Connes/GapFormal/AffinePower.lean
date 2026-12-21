import Connes.GapFormal.Inspection
import Connes.GapFormal.Tables
import Connes.GapFormal.BinaryCode

/-! Dinur/paper/schedules.tex. Keep answer types abstract across steps.
This avoids reducing any of the huge finite cardinalities inside a later proof (sec:schedules). -/
noncomputable section

namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgePath
open scoped Classical
set_option maxHeartbeats 1200000

/-- A uniform comparison game ready for another closed or terminal trial. -/
def Stage (m : ℕ) (v : ℝ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
    (V : Bits m → Bits m → A → B → Bool),
    Comparison (freeGame V) ∧ Mirrors V ∧ (freeGame V).qValue ≤ v

/-- Uniform finite description, without any comparison requirement at the last step. -/
def Bound (m : ℕ) (v : ℝ) : Prop :=
  ∃ C : CGame, C.nX = 2^m ∧ C.nY = 2^m ∧ (∀ x y, C.toGame.w x y = 1) ∧
    C.coValue = 1 ∧ C.qValue ≤ v

/-- Turn the actual finite and commuting play on the affine indices into a CGame. -/
theorem finish {m : ℕ} {v : ℝ} {A B : Type} [Fintype A] [Fintype B]
    (V : Bits m → Bits m → A → B → Bool) (h : Mirrors V) (hq : (freeGame V).qValue ≤ v) :
    Bound m v := by
  let c := (Fintype.card (Bits m) : ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨C,hx,hy,_,_,hw,hco,hqa⟩ := uniform_description (freeGame V)
    (mul_pos hc hc) (fun _ _ => rfl)
  exact ⟨C,hx.trans (bits_card _),hy.trans (bits_card _),hw,hco.trans
    (Mirrors.co_one _ h ((free_total V).trans_ne one_ne_zero)),hqa.le.trans hq⟩

end MIPStar.GapFormal

/-! Dinur/paper/balanced.tex, thm:subpower, and segment.tex.
Use the low-level guarantee for arbitrary trials, including extra data tests. -/
namespace MIPStar.GapFormal.Affine

section
open MIPStar.Connes.Dinur BridgeJoin BridgePath BridgeFiber
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {X Y A B C : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {b h j r q : ℕ} {a : X → ℕ} {d : Y → ℕ}
    (P : Side X b h r a) (Q : Side Y b j q d) (T : Trial X Y A B C) {v : ℝ}

/-- The only remaining soundness goal after the uniform affine reduction. -/
def Prices (b h j r q : ℕ) (a : X → ℕ) (d : Y → ℕ) (T : Trial X Y A B C) (v : ℝ) :=
  ∀ s, Guarantee A B (Side.coeff b h a) (Side.coeff b j d) (Side.joint b b h j r q a d)
    T.bad T.extra s → s ≤ v

/-- Finite strategies, including arbitrary joint measurements on whole lists. -/
theorem side_qValue (hv : 0 ≤ v) (price : Prices b h j r q a d T v) :
    (powered P.code Q.code T).qValue ≤ v := by
  refine Game.qValue_le _ hv ?_
  intro ι κ _ _ _ _ S
  have h₀ := strategy_guarantee P.code Q.code T S
  rw [P.coeff_eq,Q.coeff_eq,P.charge_eq] at h₀
  exact price _ h₀

include P Q in
/-- With vacuous extra tests the resulting game can be used again. -/
theorem side_stage (hv : 0 ≤ v) (hm : Mirrors (cell T))
    (hex : ∀ x y a b, T.extra x y a b = true)
    (price : Prices b h j r q a d T v) : Stage b v := by
  refine ⟨Seed (ZMod 2) (Bits b) (Bits r) → Seed (ZMod 2) (Bits b) (Bits q) → A,
    Seed (ZMod 2) (Bits b) (Bits q) → Seed (ZMod 2) (Bits b) (Bits r) → B,
    inferInstance,inferInstance,inferInstance,inferInstance,T.win P.code.decode Q.code.decode,
    inspection_comparison T hex _ _,inspection_mirrors T hm _ _,?_⟩
  exact side_qValue P Q T hv price

include P Q in
/-- Arbitrary extra tests are allowed at the final step. -/
theorem side_finish (hv : 0 ≤ v) (hm : Mirrors (cell T))
    (price : Prices b h j r q a d T v) : Bound b v :=
  finish (T.win P.code.decode Q.code.decode)
    (inspection_mirrors T hm _ _) (side_qValue P Q T hv price)

end

/-! schedules.tex, sec:schedules. Slots, prefix capacities and role charges for all three binary
rows. The optional fourth prompt uses H = Unit in a closed trial and Empty at the end. -/
section
open MIPStar.Connes.Dinur BridgePath
open scoped Classical
set_option maxHeartbeats 2000000

/-- First two rows, optional fourth row, and one row per special label. -/
abbrev Row (H L : Type) := (Bool ⊕ H) ⊕ L
/-- Column 3, optional column 4, and the two ordinary two-bit columns. -/
abbrev Col (H : Type) := (Unit ⊕ H) ⊕ Bool

variable {H L : Type}
/-- First ordinary row. -/
abbrev r1 : Row H L := .inl (.inl false)
/-- Second ordinary row. -/
abbrev r2 : Row H L := .inl (.inl true)
/-- Row carrying the selected character label. -/
abbrev r3 (l : L) : Row H L := .inr l
/-- Optional row for an auxiliary comparison. -/
abbrev r4 (i : H) : Row H L := .inl (.inr i)
/-- First ordinary column. -/
abbrev c1 : Col H := .inr false
/-- Second ordinary column. -/
abbrev c2 : Col H := .inr true
/-- Column with the short prefix. -/
abbrev c3 : Col H := .inl (.inl ())
/-- Optional column for an auxiliary comparison. -/
abbrev c4 (i : H) : Col H := .inl (.inr i)

/-- Identify the square inside the larger prompt alphabets. -/
def roles (H L : Type) : Roles (Row H L) (Col H) L :=
  ⟨r1,r2,r3,c1,c2,c3⟩

/-- Two concrete codes with the paper's row and column depths. -/
structure Layout (H : Type) (K b h j r t u : ℕ) where
  rows : Side (Row H (Labels K)) b h r (depth t r)
  cols : Side (Col H) b j 2 (depth u 2)

variable {K b h j r t u : ℕ}

/-- Integer constraints sufficient to allocate both codes. -/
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

/-- Prices for the nine ordinary character comparisons. -/
theorem fit (H L : Type) (b h j r t u : ℕ) :
    Fits (roles H L) (Rates.bits b b h j r 2 t u)
      (Side.coeff b h (depth t r)) (Side.coeff b j (depth u 2))
      (Side.joint b b h j r 2 (depth t r) (depth u 2)) := by
  constructor <;> intros <;> rfl

/-- In the closed case even the hybrid column has depth two. -/
theorem fit_closed (L : Type) (b h j r t : ℕ) :
    ClosedFits (roles Unit L) (r4 ()) (c4 ()) (Rates.bits b b h j r 2 t 2)
      (Side.coeff b h (depth t r)) (Side.coeff b j (depth 2 2))
      (Side.joint b b h j r 2 (depth t r) (depth 2 2)) :=
  ⟨fit _ _ _ _ _ _ _ _,le_rfl,le_rfl,le_rfl⟩

/-- All binary encodings used in the direct schedule. -/
theorem layouts :
    Nonempty (Layout Unit 3000 66 34 33 14 5 2) ∧
    Nonempty (Layout Unit 160 59 30 29 10 3 2) ∧
    Nonempty (Layout Empty 96 31 16 14 9 3 1) := by
  refine ⟨?_,?_,?_⟩ <;> apply layout_exists <;> norm_num

end

end MIPStar.GapFormal.Affine

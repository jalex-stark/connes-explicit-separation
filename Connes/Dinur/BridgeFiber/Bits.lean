import Connes.Dinur.BridgeFiber.Plan

/-!
Bit-count specializations. Each side may use its own field degree. The
coordinate prefix map works for unequal letter depths and for arbitrary
finite fields, after determining the cardinalities in bits.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open Finset

section Finite

variable {F X K V Y W : Type} {Z : X → Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
  [Fintype V] [Fintype W] [DecidableEq Y]

theorem fiber_lower_bits [Fintype Y] (H : V →ₗ[K] Y) (x : V)
    {b h : ℕ} (hb : Fintype.card V = 2 ^ b) (hh : Fintype.card Y = 2 ^ h) (le : h ≤ b) :
    2 ^ (b - h) ≤ (fiber H x).card := by
  have lower := fiber_lower H x
  rw [hb, hh] at lower
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ h)
  rw [← pow_add, Nat.add_sub_of_le le]
  exact lower

end Finite

/-- Coordinate restriction to the first a field symbols of an r-symbol word. -/
def leading (K : Type) [Field K] {a r : ℕ} (le : a ≤ r) :
    (Fin r → K) →ₗ[K] (Fin a → K) where
  toFun w i := w (Fin.castLE le i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leading_onto (K : Type) [Field K] {a r : ℕ} (le : a ≤ r) :
    Function.Surjective (leading K le) := by
  intro z
  refine ⟨fun i => if h : i.val < a then z ⟨i.val, h⟩ else 0, ?_⟩
  funext i
  simp [leading, i.isLt]

theorem card_coordinates (K : Type) [Fintype K] {n q : ℕ}
    (hK : Fintype.card K = 2 ^ q) (hn : q ∣ n) :
    Fintype.card (Fin (n / q) → K) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, hK, ← pow_mul, Nat.mul_div_cancel' hn]

/-- One side's dimensions and prefix depths in bits. -/
structure Widths (X : Type) where
  q : ℕ
  b : ℕ
  h : ℕ
  r : ℕ
  a : X → ℕ
  qb : q ∣ b
  qh : q ∣ h
  qr : q ∣ r
  qa : ∀ x, q ∣ a x
  gap : h < b
  fits : r ≤ b - h
  depth : ∀ x, a x ≤ r

namespace Widths

variable {X F : Type} (D : Widths X) (K : Type)

abbrev Index := Fin (D.b / D.q) → K
abbrev Exposed := Fin (D.h / D.q) → K
abbrev Word := Fin (D.r / D.q) → K
abbrev Head (x : X) := Fin (D.a x / D.q) → K

variable [Field K] [Fintype K] [DecidableEq K]

variable (hK : Fintype.card K = 2 ^ D.q)
  (π : F → D.Index K →ₗ[K] D.Exposed K) (rep : F → D.Index K)
  (word : ∀ x, D.Head K x)

end Widths

#print axioms fiber_lower_bits

end MIPStar.Connes.Dinur.BridgeFiber

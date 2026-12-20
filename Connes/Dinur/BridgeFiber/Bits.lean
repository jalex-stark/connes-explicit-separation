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

/-- Package arbitrary field-linear spaces whose cardinalities are given in bits. -/
def Plan.ofBits [Fintype Y] (π : F → V →ₗ[K] Y) (rep : F → V)
    (C : ∀ x, W →ₗ[K] Z x) (onto : ∀ x, Function.Surjective (C x)) (word : ∀ x, Z x)
    {b h r : ℕ} (hb : Fintype.card V = 2 ^ b) (hh : Fintype.card Y = 2 ^ h)
    (hr : Fintype.card W = 2 ^ r) (gap : h < b) (fits : r ≤ b - h) :
    Plan F X K V Y W Z where
  π := π
  rep := rep
  C := C
  onto := onto
  b := word
  n := 2 ^ (b - h)
  large := one_lt_pow₀ (by decide) (Nat.sub_ne_zero_of_lt gap)
  enough := by rw [hr]; exact Nat.pow_le_pow_right (by decide) fits
  lower f := fiber_lower_bits (π f) (rep f) hb hh gap.le

theorem Plan.g_bits (P : Plan F X K V Y W Z) {r n : ℕ}
    (hr : Fintype.card W = 2 ^ r) (hn : P.n = 2 ^ n) :
    P.g = 1 - ((2 : ℝ) ^ r - 1) / (2 ^ n : ℝ) := by
  simp [Plan.g, hr, hn]

theorem Plan.coeff_bits [DecidableEq V] [Fintype (V →ₗ[K] W)]
    [∀ x, Fintype (Z x)] [∀ x, DecidableEq (Z x)]
    (P : Plan F X K V Y W Z) (x : X) {a n : ℕ}
    (ha : Fintype.card (Z x) = 2 ^ a) (hn : P.n = 2 ^ n) :
    P.scheme.coeff x = ((2 : ℝ) ^ a - 1) / ((2 : ℝ) ^ n - 1) := by
  simp [Plan.scheme, ha, hn]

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

/-- Concrete coordinate sampler. The exposure matrix and representative may
be projections of a larger flag that also records the opposite side. -/
def plan (hK : Fintype.card K = 2 ^ D.q)
    (π : F → D.Index K →ₗ[K] D.Exposed K) (rep : F → D.Index K)
    (word : ∀ x, D.Head K x) :
    Plan F X K (D.Index K) (D.Exposed K) (D.Word K) (D.Head K) := by
  let le (x : X) : D.a x / D.q ≤ D.r / D.q := Nat.div_le_div_right (D.depth x)
  exact Plan.ofBits π rep (fun x => leading K (le x)) (fun x => leading_onto K (le x))
    word (card_coordinates K hK D.qb) (card_coordinates K hK D.qh) (card_coordinates K hK D.qr)
    D.gap D.fits

variable (hK : Fintype.card K = 2 ^ D.q)
  (π : F → D.Index K →ₗ[K] D.Exposed K) (rep : F → D.Index K)
  (word : ∀ x, D.Head K x)

theorem plan_g :
    (D.plan K hK π rep word).g = 1 - ((2 : ℝ) ^ D.r - 1) / (2 ^ (D.b - D.h) : ℝ) :=
  (D.plan K hK π rep word).g_bits (card_coordinates K hK D.qr) (n := D.b - D.h) rfl

theorem plan_coeff [Fintype (D.Index K →ₗ[K] D.Word K)] (x : X) :
    (D.plan K hK π rep word).scheme.coeff x =
      ((2 : ℝ) ^ D.a x - 1) / ((2 : ℝ) ^ (D.b - D.h) - 1) :=
  (D.plan K hK π rep word).coeff_bits x (card_coordinates K hK (D.qa x)) (n := D.b - D.h) rfl

end Widths

#print axioms fiber_lower_bits
#print axioms Plan.ofBits
#print axioms Widths.plan
#print axioms Widths.plan_g
#print axioms Widths.plan_coeff

end MIPStar.Connes.Dinur.BridgeFiber

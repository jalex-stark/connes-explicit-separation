module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Connes.RootSOS.Check
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! KAZHDAN.md §2. Positive semidefiniteness of the integer Gram matrix.
H approximates 16384 times a square root of G - 30 I. Only **exact** integer
inequalities are used. The diagonal margin 30*16384² equals 120*bias,
so a uniform entrywise error bound implies positivity by summing the
elementary two-vector inequality. -/

namespace MIPStar.Connes.RootSOS

open Finset

/-- Real bilinear pairing. We do not require definiteness or completeness. -/
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Positivity and symmetry, allowing the normalized matrix trace as a special case. -/
structure Positive (B : Form V) : Prop where
  symm (x y : V) : B x y = B y x
  nonneg (x : V) : 0 ≤ B x x

variable {B : Form V}

theorem Positive.pair (h : Positive B) (x y : V) :
    2 * |B x y| ≤ B x x + B y y := by
  have a := h.nonneg (x+y)
  have b := h.nonneg (x-y)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h.symm y x] at a b
  rw [abs_eq_max_neg]
  rcases le_total (B x y) (-(B x y)) with t | t
  · rw [max_eq_right t]
    linarith
  · rw [max_eq_left t]
    linarith

namespace Witness

/-- The exact matrix product HHᵀ, with no rounding in the product. -/
def hh (A : Witness) (i j : ℕ) : ℝ := ∑ k : Core, A.root i k * A.root j k

/-- Successful check of all 14,400 integer inequalities. -/
def Factor (A : Witness) : Prop := ∀ i : Core, A.factorCheck i = true

variable {A : Witness}

theorem hh_eq (W : Witness) (i j : ℕ) :
    W.hh i j = (W.rootDot i j : ℝ) + 120 * bias * bias -
      ((W.rootSum i : ℝ) + W.rootSum j) * bias := by
  simp only [hh, root, rootDot, rootSum, tally_eq, Nat.cast_sum, Nat.cast_mul, sub_mul,
    mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem Factor.bound (h : A.Factor) (i j : Core) :
    |A.hh i j + (if i = j then 120 * (bias : ℝ) else 0) - scale * A.gram i j| ≤
      (bias : ℝ) := by
  let p := A.rootDot i j + 120 * bias * bias + (shift + liftE i j) * scale +
    (if i.val = j.val then 120 * bias else 0)
  let q := (A.rootSum i + A.rootSum j) * bias + (A.raw i j + liftD i j) * scale
  have t : (Nat.ble p (q + bias) && Nat.ble q (p + bias)) = true :=
    every_iff.mp (h i) j j.isLt
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at t
  have a : (p : ℝ) ≤ (q : ℝ) + bias := by exact_mod_cast t.1
  have b : (q : ℝ) ≤ (p : ℝ) + bias := by exact_mod_cast t.2
  have e : A.hh i j + (if i = j then 120 * (bias : ℝ) else 0) - scale * A.gram i j =
      (p : ℝ) - (q : ℝ) := by
    rw [hh_eq]
    simp only [gram, coeff, p, q, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ite, Nat.cast_zero, Fin.val_inj]
    ring
  rw [e, abs_le]
  constructor <;> linarith only [a,b]

theorem hh_pos (A : Witness) (hb : Positive B) (v : Core → V) :
    0 ≤ ∑ i : Core, ∑ j : Core, A.hh i j * B (v i) (v j) := by
  let w (k : Core) := ∑ i : Core, A.root i k • v i
  have pos : 0 ≤ ∑ k, B (w k) (w k) := sum_nonneg (fun k _ => hb.nonneg _)
  have e (k : Core) : B (w k) (w k) =
      ∑ i : Core, ∑ j : Core, A.root i k * A.root j k * B (v i) (v j) := by
    simp only [w, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      mul_sum, mul_assoc]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hb.symm (v j) (v i)]
  simp_rw [e] at pos
  simp only [hh, sum_mul]
  rw [sum_comm] at pos
  refine pos.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]

theorem Factor.entry (h : A.Factor) (hb : Positive B) (v : Core → V) (i j : Core) :
    2 * (A.hh i j * B (v i) (v j)) +
      (if i = j then 240 * (bias : ℝ) * B (v i) (v i) else 0) ≤
    2 * scale * (A.gram i j * B (v i) (v j)) +
      bias * (B (v i) (v i) + B (v j) (v j)) := by
  let d := A.hh i j + (if i = j then 120 * (bias : ℝ) else 0) - scale * A.gram i j
  let x := B (v i) (v j)
  have h1 : d * x ≤ bias * |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h.bound i j) (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (hb.pair (v i) (v j)) (Nat.cast_nonneg (α := ℝ) bias)
  dsimp only [d, x] at h1
  by_cases e : i = j
  · subst j
    simp only [ite_true] at h1 ⊢
    linarith only [h1,h2]
  · simp only [e, ite_false] at h1 ⊢
    linarith only [h1,h2]

private theorem diagonal_sum (f : Core → ℝ) :
    (∑ i : Core, ∑ j : Core, if i = j then 240 * (bias : ℝ) * f i else 0) =
      ∑ i : Core, ∑ j : Core, (bias : ℝ) * (f i + f j) := by
  simp only [sum_ite_eq, mem_univ, ite_true, ← mul_sum, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Positive semidefiniteness as a sum of squares tested against arbitrary vectors. -/
theorem Factor.positive (h : A.Factor) (hb : Positive B) (v : Core → V) :
    0 ≤ ∑ i : Core, ∑ j : Core, A.gram i j * B (v i) (v j) := by
  have s := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => h.entry hb v i j
  simp only [sum_add_distrib] at s
  rw [diagonal_sum (fun i => B (v i) (v i)), add_le_add_iff_right] at s
  simp only [← mul_sum] at s
  have h0 : 0 < 2 * (scale : ℝ) := by norm_num [scale]
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num) (A.hh_pos hb v)).trans s) h0

#print axioms Factor.positive

end Witness
end MIPStar.Connes.RootSOS

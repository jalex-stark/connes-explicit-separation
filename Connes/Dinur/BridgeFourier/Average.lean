import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform finite averages and a support-sensitive Cauchy inequality. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

def mean (f : X → ℝ) : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

def variance (f : X → ℝ) : ℝ := mean (fun x => f x ^ 2) - mean f ^ 2

def bit (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma bit_true {p : Prop} (h : p) : bit p = 1 := if_pos h
@[simp] lemma bit_false {p : Prop} (h : ¬p) : bit p = 0 := if_neg h

lemma bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases a : p
  · rw [bit_true a, bit_true (h a)]
  · rw [bit_false a]
    unfold bit
    split <;> simp

lemma card_pos [Nonempty X] : 0 < (Fintype.card X : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma mean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

@[simp] lemma mean_const [Nonempty X] (c : ℝ) : mean (fun _ : X => c) = c := by
  unfold mean
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ card_pos.ne', one_mul]

lemma mean_mul_const (f : X → ℝ) (a : ℝ) : mean (fun x => f x * a) = mean f * a := by
  unfold mean
  rw [← sum_mul, mul_assoc]

lemma mean_const_mul (a : ℝ) (f : X → ℝ) : mean (fun x => a * f x) = a * mean f := by
  unfold mean
  rw [← mul_sum, mul_left_comm]

lemma mean_sum (f : X → Y → ℝ) :
    mean (fun x => ∑ y, f x y) = ∑ y, mean (fun x => f x y) := by
  unfold mean
  rw [sum_comm, mul_sum]

lemma mean_comm (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  unfold mean
  rw [← mul_sum, ← mul_sum, sum_comm, mul_left_comm]

lemma mean_prod (f : X × Y → ℝ) :
    mean f = mean (fun x => mean (fun y => f (x, y))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← mul_sum, mul_inv, mul_assoc]

lemma mean_separate (f : X → ℝ) (g : Y → ℝ) :
    mean (fun z : X × Y => f z.1 * g z.2) = mean f * mean g := by
  rw [mean_prod]
  simp_rw [mean_const_mul, mean_mul_const]

lemma mean_equiv (e : X ≃ Y) (f : Y → ℝ) : mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [e.sum_comp, Fintype.card_congr e]

lemma support_bound (f : X → ℝ) (P : X → Prop) (δ : ℝ)
    (hz : ∀ x, ¬ P x → f x = 0) (hP : mean (fun x => bit (P x)) ≤ δ) :
    mean f ^ 2 ≤ δ * mean (fun x => f x ^ 2) := by
  have h : (∑ x, f x) ^ 2 ≤ (∑ x, bit (P x)) * ∑ x, f x ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro i _
      unfold bit
      split <;> simp
    · exact fun i _ => sq_nonneg _
    · intro i _
      by_cases hi : P i
      · simp [hi]
      · simp [hi, hz i hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (by unfold mean; positivity))
  unfold mean
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by exact le_of_eq (by ring))

end MIPStar.Connes.Dinur.BridgeFourier

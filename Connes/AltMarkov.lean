module

public import Connes.AltStatement

@[expose] public section
/-! ALT, arXiv:2609.37761v2, pre:lazy-markov and pre:energy.
The real trace pairing is used throughout. -/
namespace MIPStar.ConnesALT

open Microstate Matrix ConnesRound Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d h : ℕ}

/-- The two inverse conjugations, paired as in pre:lazy-markov. -/
def symmStep (u : unitary (M d)) (x : M d) :=
  u.val * x * u.valᴴ + u.valᴴ * x * u.val

/-- ALT pre:lazy-markov, in one coordinate. -/
def markov (u : Fin h → unitary (M d)) (x : M d) :=
  (1/2 : ℝ) • x + (4 * h : ℝ)⁻¹ • ∑ j, symmStep (u j) x

theorem energy_pos (u : Fin h → M d) (x : M d) : 0 ≤ energy u x := by
  exact div_nonneg (sum_nonneg (fun _ _ => q_pos _)) (by positivity)

theorem bracket_bound (u : unitary (M d)) (x : M d) : q (bracket u.val x) ≤ 4 * q x := by
  have ha : q (0 - x * u.val) = q x := by
    rw [q_symm, sub_zero, q_right]
  have h := q_split (u.val * x) 0 (x * u.val)
  rw [ha, sub_zero, q_left] at h
  unfold bracket
  linarith

/-- Upper bound in the lazy normalization. -/
theorem energy_le [NeZero h] (u : Fin h → unitary (M d)) (x : M d) :
    energy (fun j => (u j).val) x ≤ q x := by
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  apply (div_le_iff₀ (by positivity : 0 < (4 * h : ℝ))).mpr
  have t := sum_le_sum (s := univ) (fun j _ => bracket_bound (u j) x)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t
  linarith

theorem bracket_trace (u : unitary (M d)) (x : M d) :
    q (bracket u.val x) = 2 * q x - tr (xᴴ * symmStep u x) := by
  have e : tr (xᴴ * (u.val * x * u.valᴴ)) =
      tr ((u.val * x)ᴴ * (x * u.val)) := by
    rw [← tr_adj (xᴴ * _), conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose]
    rw [rotate (u.val * _) x, ← Matrix.mul_assoc x u.val, rotate (x * u.val)]
  have f : tr (xᴴ * (u.valᴴ * x * u.val)) =
      tr ((u.val * x)ᴴ * (x * u.val)) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [bracket, q_expand, q_left, q_right, symmStep, mul_add, tr_add, e, f]
  ring

/-- ALT pre:energy. The squared commutator form is the Dirichlet form of T. -/
theorem energy_eq [NeZero h] (u : Fin h → unitary (M d)) (x : M d) :
    energy (fun j => (u j).val) x = tr (xᴴ * (x - markov u x)) := by
  simp only [energy, bracket_trace, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [markov, mul_sub, tr_sub, mul_add, tr_add, mul_smul_comm,
    mul_smul_comm, tr_smul, tr_smul, Finset.mul_sum, tr_sum, q]
  have h0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  field_simp
  ring

/-- The two quadratic form bounds, including positivity of the lazy average. -/
theorem markov_range [NeZero h] (u : Fin h → unitary (M d)) (x : M d) :
    0 ≤ tr (xᴴ * markov u x) ∧ tr (xᴴ * markov u x) ≤ q x := by
  have ht := energy_eq u x
  rw [mul_sub, tr_sub] at ht
  change energy (fun j => (u j).val) x = q x - tr (xᴴ * markov u x) at ht
  constructor <;> linarith [energy_pos (fun j => (u j).val) x, energy_le u x]

theorem symm_trace (u : unitary (M d)) (x : M d) : tr (symmStep u x) = 2 * tr x := by
  have h1 : u.valᴴ * u.val = 1 := u.prop.1
  have h2 : u.val * u.valᴴ = 1 := u.prop.2
  rw [symmStep, tr_add, cycle u.val x u.valᴴ, cycle u.valᴴ x u.val, h1, h2, one_mul]
  ring

/-- The trace preserving property in pre:lazy-markov. -/
theorem markov_trace [NeZero h] (u : Fin h → unitary (M d)) (x : M d) :
    tr (markov u x) = tr x := by
  simp only [markov, tr_add, tr_smul, tr_sum, symm_trace, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  field_simp
  ring

theorem symm_balanced (u : unitary (M d)) (x y : M d) :
    tr (xᴴ * symmStep u y) = tr ((symmStep u x)ᴴ * y) := by
  simp only [symmStep, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose, add_mul, mul_add, tr_add]
  have hr (a b c d' : M d) : tr (a * (b * c * d')) = tr (d' * (a * b) * c) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cycle]
  rw [hr xᴴ u.val y u.valᴴ, hr xᴴ u.valᴴ y u.val, add_comm]

/-- Self-adjointness in pre:lazy-markov, for the real trace pairing. -/
theorem markov_balanced (u : Fin h → unitary (M d)) (x y : M d) :
    tr (xᴴ * markov u y) = tr ((markov u x)ᴴ * y) := by
  simp only [markov, conjTranspose_add, conjTranspose_smul, conjTranspose_sum,
    star_trivial, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.sum_mul,
    Finset.mul_sum, tr_add, tr_smul, tr_sum, symm_balanced]

#print axioms energy_le
#print axioms energy_eq
#print axioms markov_range
#print axioms markov_trace
#print axioms markov_balanced

end
end MIPStar.ConnesALT

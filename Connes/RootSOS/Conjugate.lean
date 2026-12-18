module

public import Connes.RootSOS.HS
public import Mathlib.Tactic.Module

@[expose] public section
/-! KAZHDAN.md §2. Applying the orbit-kernel inequality to conjugations.
The estimates use the Hilbert–Schmidt distance of the relators themselves. -/

namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

/-- Orbit of x under conjugation. -/
def ad (x : M d) (a : unitary (M d)) := a.val * x * a.valᴴ

theorem ad_one (x : M d) : ad x 1 = x := by
  change (1 : M d) * x * (1 : M d)ᴴ = x
  rw [conjTranspose_one, one_mul, mul_one]

theorem ad_mul (x : M d) (a b : unitary (M d)) : ad x (a*b) = ad (ad x b) a := by
  change a.val * b.val * x * (a.val * b.val)ᴴ = _
  simp only [ad, conjTranspose_mul, Matrix.mul_assoc]

theorem ad_inv (x : M d) (a : unitary (M d)) : ad x a⁻¹ = a.valᴴ * x * a.val := by
  change a.valᴴ * x * (a.valᴴ)ᴴ = _
  rw [conjTranspose_conjTranspose]

theorem ad_sub (x y : M d) (a : unitary (M d)) : ad (x-y) a = ad x a - ad y a := by
  rw [ad, mul_sub, sub_mul, ad, ad]

theorem ad_q (x : M d) (a : unitary (M d)) : q (ad x a) = q x := by
  rw [ad, q_adjoint_right, q_left]

theorem ad_pair (x y : M d) (a : unitary (M d)) : pair (ad x a) (ad y a) = pair x y := by
  have t := ad_q (x-y) a
  rw [ad_sub, q_expand, q_expand, ad_q, ad_q, ← pair_eq, ← pair_eq] at t
  linarith only [t]

/-- The coefficient of the orbit depends only on the difference of two group elements. -/
theorem ad_kernel (x : M d) (a b : unitary (M d)) :
    pair (ad x a) (ad x b) = pair (ad x 1) (ad x (a⁻¹ * b)) := by
  rw [← ad_pair (ad x a) (ad x b) a⁻¹, ← ad_mul, inv_mul_cancel, ← ad_mul]

/-- Each positive displacement has precisely the commutator norm used by ALT. -/
theorem ad_bracket (x : M d) (a : unitary (M d)) :
    q (ad x a - ad x 1) = q (bracket a.val x) := by
  have e : a.val * a.valᴴ = 1 := a.property.2
  have t : ad x a - ad x 1 = bracket a.val x * a.valᴴ := by
    rw [ad_one, ad, bracket, sub_mul, Matrix.mul_assoc x, e, mul_one]
  rw [t, q_adjoint_right]

/-- Conjugation of a contraction is 2-Lipschitz for normalized 2-distance. -/
theorem ad_lip (x : M d) (hx : ‖x‖ ≤ 1) (a b : unitary (M d)) :
    hs (ad x a - ad x b) ≤ 2 * hs (a.val - b.val) := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (hs_nonneg _))
  rw [hs_sq, mul_pow, hs_sq]
  have t := q_split (a.val * x * a.valᴴ) (b.val * x * a.valᴴ) (b.val * x * b.valᴴ)
  rw [← sub_mul (a.val * x) (b.val * x), ← sub_mul a.val b.val, q_adjoint_right,
    ← mul_sub (b.val*x), ← conjTranspose_sub,
    Matrix.mul_assoc b.val x (a.val - b.val)ᴴ, q_left] at t
  have y := q_contract_left x hx (a.val - b.val)ᴴ
  rw [q_adj] at y
  unfold ad
  linarith only [t, y, q_contract_right x hx (a.val - b.val)]

theorem ad_coefficient (x : M d) (hx : ‖x‖ ≤ 1) (a b : unitary (M d)) :
    |pair (ad x 1) (ad x a) - pair (ad x 1) (ad x b)| ≤ 2 * (uCost d).dist a b := by
  rw [ad_one, ← map_sub]
  exact (hs_cs _ _).trans
    ((mul_le_of_le_one_left (hs_nonneg _) (hs_contraction x hx)).trans (ad_lip x hx a b))

theorem ad_smul (r : ℝ) (x : M d) (a : unitary (M d)) :
    ad (r • x) a = r • ad x a := by rw [ad, ad, mul_smul_comm, smul_mul_assoc]

/-- Scaling extends the coefficient estimate to every bounded lift. -/
theorem ad_coefficient_norm (x : M d) (a b : unitary (M d)) :
    |pair (ad x 1) (ad x a) - pair (ad x 1) (ad x b)| ≤
      (2 * ‖x‖^2) * (uCost d).dist a b := by
  by_cases h : x = 0
  · subst x
    simp [ad]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr h
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  have lp (g : unitary (M d)) :
      pair (ad x 1) (ad x g) = ‖x‖^2 * pair (ad y 1) (ad y g) := by
    have t : ‖x‖ • y = x := smul_inv_smul₀ hp.ne' x
    conv_lhs => rw [← t]
    simp only [ad_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  rw [lp a, lp b, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (ad_coefficient y hy a b) (sq_nonneg _)).trans_eq ?_
  ring

/-- The Laplacian in the paper is 4h times one minus the lazy Markov operator. -/
theorem ad_markov (u : Fin 6 → unitary (M d)) (x : M d) :
    (∑ i, ((ad x 1 + ad x 1) - (ad x (u i) + ad x ((u i)⁻¹)))) =
      (24 : ℝ) • (x - markov u x) := by
  have e (i : Fin 6) : ad x (u i) + ad x ((u i)⁻¹) = symmStep (u i) x := by
    rw [ad_inv, ad, symmStep]
  simp only [ad_one, e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, markov,
    Nat.cast_ofNat]
  module

#print axioms ad_kernel
#print axioms ad_coefficient
#print axioms ad_markov

end
end MIPStar.Connes.RootSOS

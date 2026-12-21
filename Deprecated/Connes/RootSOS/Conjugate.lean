import Connes.RootSOS.Conjugate
import Deprecated.Connes.RootSOS.HS

/-! Declarations formerly in `Connes.RootSOS.Conjugate` that no main theorem uses. -/

/-! KAZHDAN.md §2. Applying the orbit-kernel inequality to conjugations.
The estimates use the Hilbert–Schmidt distance of the relators themselves. -/

namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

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

#print axioms ad_coefficient

end
end MIPStar.Connes.RootSOS

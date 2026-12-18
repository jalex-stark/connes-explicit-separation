module

public import Connes.Win.Effects

@[expose] public section
/-! SQUARES.md §2, the negative central summand.
We work on the entire Hilbert space and impose the central sign on a single vector.
Subtracting the translate by the nonidentity involution gives a nonzero state. -/
namespace MIPStar.Connes.Win

open ContinuousLinearMap Finset
open scoped InnerProductSpace

noncomputable section

variable {G : Type} [Group G]

/-- Unnormalized signed trace vector. -/
def traceVec (j : G) : H G := ∑ i, (delta .L i i 1 - delta .L i i j)

theorem traceVec_ne (j : G) (hj : j ≠ 1) : traceVec j ≠ 0 := by
  classical
  have h : ⟪delta .L 0 0 (1 : G), traceVec j⟫_ℂ = 1 := by
    rw [traceVec,inner_sum,sum_eq_single 0]
    · rw [inner_sub_right,delta_inner,delta_inner]
      simp [hj.symm]
    · intro i _ hi
      simp [inner_sub_right,delta_inner,hi.symm]
    · exact fun h => False.elim (h (mem_univ _))
  intro he
  rw [he,inner_zero_right] at h
  exact zero_ne_one h

/-- The normalized signed trace vector. -/
def state (j : G) : H G := (‖traceVec j‖ : ℂ)⁻¹ • traceVec j

theorem state_norm (j : G) (hj : j ≠ 1) : ‖state j‖ = 1 := by
  rw [state,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (traceVec_ne j hj))

/-- Signed basis vector in the coefficient space after removing Alice's column. -/
def token (j : G) (i : Fin 4) (g : G) : K G := e (i,g) - e (i,j*g)

theorem token_sign {j : G} (hj : j*j = 1) (i : Fin 4) (g : G) (f : Bool) :
    token j i ((if f then j else 1) * g) = (pm f : ℂ) • token j i g := by
  cases f <;> simp [token, pm, ← mul_assoc,hj]

/-- Single term obtained on applying Bob's effect and then Alice's column adjoint.
The central element commutes through Alice's left translation. -/
theorem column_cross {j : G} (hc : ∀ g : G, j*g = g*j) (v w : Fin 4 → G)
    (x y : Fin 4 → ℤ) (i : Fin 4) :
    adjoint (column .L v x) (effect .R w 2 y (delta .L i i 1 - delta .L i i j)) =
      ∑ t, (((2 : ℂ)⁻¹ * ((y t : ℂ) * y i)) * x i) •
        token j t ((v i)⁻¹ * w i * (w t)⁻¹) := by
  simp only [map_sub,effect_R,map_sum,map_smul,column_adjoint,one_mul]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [Int.cast_ofNat, smul_smul, token, smul_sub, mul_comm (y i : ℂ) (y t : ℂ), mul_assoc]
  rw [← mul_assoc (v i)⁻¹ j, ← hc, mul_assoc]

/-- The vanished overlap criterion for two measurements, before specializing
to the two nonzero entries of Bob's column. -/
theorem effect_zero {j : G} (hc : ∀ g : G, j*g = g*j) (v w : Fin 4 → G)
    (n : ℤ) (x y : Fin 4 → ℤ)
    (h : ∀ t, ∑ i, ((y i : ℂ) * x i) • token j t ((v i)⁻¹ * w i * (w t)⁻¹) = 0) :
    effect .L v n x (effect .R w 2 y (state j)) = 0 := by
  have hz : adjoint (column .L v x) (effect .R w 2 y (traceVec j)) = 0 := by
    rw [traceVec,map_sum,map_sum]
    simp only [column_cross hc]
    rw [sum_comm]
    apply sum_eq_zero
    intro t _
    simp only [mul_assoc (_ : ℂ), ← smul_smul (2 : ℂ)⁻¹, ← smul_smul (y t : ℂ),
      ← Finset.smul_sum,h,smul_zero]
  rw [state,map_smul,map_smul,effect,_root_.smul_apply,comp_apply,hz,
    map_zero,smul_zero,smul_zero]

#print axioms state_norm
#print axioms effect_zero

end
end MIPStar.Connes.Win

module

public import Connes.Win.Basis
public import Connes.Win.Signs

@[expose] public section
/-! Building the operators in SQUARES.md §2.
A signed column defines an inclusion of the coefficient space, up to scale.
The positive effect is this map times its adjoint divided by the squared scale. -/
namespace MIPStar.Connes.Win

open ContinuousLinearMap Finset
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {G : Type} [Group G]

/-- A column of a gate or box, with one group potential at each vertex. -/
def column (s : Face) (v : Fin 4 → G) (x : Fin 4 → ℤ) : K G →L[ℂ] H G :=
  ∑ i, (x i : ℂ) • wire s i (v i)

theorem column_apply (s : Face) (v : Fin 4 → G) (x : Fin 4 → ℤ) (k : Fin 4) (g : G) :
    column s v x (e (k,g)) = ∑ i, (x i : ℂ) • delta s i k (v i * g) := by
  simp only [column,_root_.sum_apply,_root_.smul_apply,wire_apply]

theorem column_adjoint (s : Face) (v : Fin 4 → G) (x : Fin 4 → ℤ)
    (i k : Fin 4) (g : G) :
    adjoint (column s v x) (delta s i k g) = (x i : ℂ) • e (k,(v i)⁻¹ * g) := by
  classical
  apply e_ext
  rintro ⟨l,h⟩
  rw [adjoint_inner_right, column_apply, sum_inner, sum_eq_single i]
  · rw [inner_smul_left, delta_inner, inner_smul_right, e_inner]
    simp only [map_intCast, true_and, Prod.mk.injEq, eq_inv_mul_iff_mul_eq]
  · intro n _ hn
    rw [inner_smul_left, delta_inner, ite_eq_right (fun he => hn he.1), mul_zero]
  · exact fun h => False.elim (h (mem_univ _))

/-- An effect in an amplified measurement, normalized by the column length squared. -/
def effect (s : Face) (v : Fin 4 → G) (n : ℤ) (x : Fin 4 → ℤ) : Op G :=
  (n : ℂ)⁻¹ • ((column s v x).comp (adjoint (column s v x)))

theorem effect_pos (s : Face) (v : Fin 4 → G) {n : ℤ} (hn : 0 < n) (x : Fin 4 → ℤ) :
    (effect s v n x).IsPositive := by
  apply (isPositive_self_comp_adjoint _).smul_of_nonneg
  exact inv_nonneg.mpr (by exact_mod_cast hn.le)

theorem effect_apply (s : Face) (v : Fin 4 → G) (n : ℤ) (x : Fin 4 → ℤ)
    (i k : Fin 4) (g : G) :
    effect s v n x (delta s i k g) = ∑ t,
      ((n : ℂ)⁻¹ * ((x i : ℂ) * x t)) • delta s t k (v t * ((v i)⁻¹ * g)) := by
  simp only [effect,_root_.smul_apply,comp_apply,column_adjoint,map_smul,
    column_apply,Finset.smul_sum,smul_smul]

theorem effect_R (v : Fin 4 → G) (n : ℤ) (x : Fin 4 → ℤ) (i k : Fin 4) (g : G) :
    effect .R v n x (delta .L i k g) = ∑ t,
      ((n : ℂ)⁻¹ * ((x k : ℂ) * x t)) • delta .L i t (g * (v k * (v t)⁻¹)) := by
  rw [delta_L, effect_apply]
  simp only [delta_R,mul_inv_rev,inv_inv,mul_assoc]

theorem commute (v w : Fin 4 → G) (n t : ℤ) (x y : Fin 4 → ℤ) :
    effect .L v n x * effect .R w t y = effect .R w t y * effect .L v n x := by
  apply op_ext .L
  intro i k g
  rw [mul_apply_eq_comp, mul_apply_eq_comp, effect_R, effect_apply, map_sum, map_sum]
  simp only [map_smul, effect_R, effect_apply .L, Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  rw [smul_comm]
  simp only [mul_assoc]

theorem gram_cast {f : Fin 4 → Fin 4 → ℤ} {n : ℤ} (hf : Complete f n) (i t : Fin 4) :
    ∑ a, (f a i : ℂ) * f a t = if i = t then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_four]
  have h := hf.rows i t
  unfold gram at h
  exact_mod_cast h

/-- The effects of each measurement form a partition of the identity. -/
theorem effect_sum (s : Face) (v : Fin 4 → G) {n : ℤ} {f : Fin 4 → Fin 4 → ℤ}
    (hf : Complete f n) : ∑ a, effect s v n (f a) = 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hf.pos.ne'
  apply op_ext s
  intro i k g
  simp only [_root_.sum_apply,effect_apply,one_apply_eq_self]
  rw [sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, gram_cast hf]
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl, inv_mul_cancel₀ hn, one_smul, mul_inv_cancel_left]
  · intro t _ h
    rw [ite_eq_right h.symm, mul_zero, zero_smul]
  · exact fun h => False.elim (h (mem_univ _))

#print axioms effect_pos
#print axioms effect_sum
#print axioms commute

end
end MIPStar.Connes.Win

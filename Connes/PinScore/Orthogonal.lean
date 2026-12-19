import Connes.PinScore.Distance

/-! Orthogonal event vectors determine a coarse event on the state. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem dot_add (u v w : H) : dprod (u+v) w = dprod u w + dprod v w := by
  simp [dprod]

theorem dot_add' (u v w : H) : dprod w (u+v) = dprod w u + dprod w v := by
  simp [dprod]

theorem dot_sum {I : Type} [Fintype I] (x : I → H) (w : H) :
    dprod (∑ i, x i) w = ∑ i, dprod (x i) w := by
  simp only [dprod,sum_inner,Complex.re_sum]

theorem dot_sum' {I : Type} [Fintype I] (x : I → H) (w : H) :
    dprod w (∑ i, x i) = ∑ i, dprod w (x i) := by
  simp only [dprod,inner_sum,Complex.re_sum]

theorem zero_gap (u v : H) (h : dprod u u + dprod v v = 2*dprod u v) : u=v := by
  rw [dprod_self,dprod_self] at h
  have t : ‖u-v‖^2 = 0 := by rw [norm_diff,h,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero t))

theorem partition {I : Type} [Fintype I] [DecidableEq I]
    (x : I → H) (d : I → ℝ) (ψ : H) (hn : ‖ψ‖ = 1)
    (h : ∀ i j, dprod (x i) (x j) = if i=j then d i else 0)
    (m : ∀ i, dprod (x i) ψ = d i) (t : ∑ i, d i = 1) :
    ∑ i, x i = ψ := by
  apply zero_gap
  rw [dprod_self ψ,hn,dot_sum,dot_sum]
  simp only [dot_sum',h,Finset.sum_ite_eq,Finset.mem_univ,if_true,m,t]
  norm_num

theorem align (u v w p ψ : H) (hp : dprod p p = dprod ψ p)
    (h : u + (v+w) = ψ) (h0 : dprod u u = dprod u p)
    (h1 : dprod v v = dprod v p) (h2 : dprod w p = 0)
    (ho : dprod u v = 0) : u + v = p := by
  apply zero_gap
  rw [hp,← h]
  simp only [dot_add,dot_add',h0,h1,h2,ho,dprod_swap v u]
  ring

#print axioms partition
#print axioms align
end MIPStar.Connes.PinScore

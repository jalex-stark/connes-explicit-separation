import Connes.BinaryScore.Geometry
import Deprecated.Connes.BinaryScore.Interface

/-! Declarations formerly in `Connes.BinaryScore.Geometry` that no main theorem uses. -/

/-! The squared normalization defect is at most four times the event consistency penalty. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem two_vectors (x y : H) :
    ‖x‖^2 ≤ 4*dprod x y + 4/3 * ‖y-x‖^2 := by
  have h : 0 ≤ dprod (x+y+y) (x+y+y) := by rw [dprod_self]; positivity
  have k : dprod (y-x) (y-x) = ‖y-x‖^2 := dprod_self _
  simp only [dprod, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    Complex.add_re, Complex.sub_re] at h k
  unfold dprod
  have e := dprod_swap y x
  have u := dprod_self x
  unfold dprod at e u
  linarith only [h, k, e, u]

variable {A : Type} [Fintype A]

private theorem sum_bound (ha : Fintype.card A = 3) (w : A → H) :
    ‖∑ i, w i‖^2 ≤ 3 * ∑ i, ‖w i‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simpa [ha] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : A => (1 : ℝ)) (fun i => ‖w i‖)

/-- No projectivity or commutativity hypotheses are needed at the vector level. -/
theorem norm_penalty (ha : Fintype.card A = 3) (ψ : H) (hψ : ‖ψ‖ = 1) (u v : A → H)
    (hu : ∀ i, ‖u i‖^2 ≤ dprod (u i) ψ)
    (hv : ∀ i, ‖v i‖^2 ≤ dprod ψ (v i)) :
    ‖ψ-∑ i, u i‖^2 ≤ 4 * (1 + (∑ i, ∑ j, dprod (u i) (v j)) -
      2 * ∑ i, dprod (u i) (v i)) := by
  have h := two_vectors (ψ-∑ i, u i) (ψ-∑ i, v i)
  rw [sub_sub_sub_cancel_left] at h
  have k := sum_bound ha (fun i => u i - v i)
  rw [Finset.sum_sub_distrib] at k
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show
      ‖u i - v i‖^2 ≤ dprod (u i) ψ + dprod ψ (v i) - 2*dprod (u i) (v i) from by
    have e := dprod_self (u i - v i)
    have c := dprod_swap (v i) (u i)
    simp only [dprod, inner_sub_left, inner_sub_right, Complex.sub_re] at e
    linarith! only [e, c, dprod_self (u i), dprod_self (v i), hu i, hv i])
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at t
  have h1 : dprod ψ ψ = 1 := by rw [dprod_self,hψ,one_pow]
  simp only [dprod, inner_sub_left, inner_sub_right, Complex.sub_re, sum_inner,
    inner_sum, Complex.re_sum, Finset.sum_sub_distrib] at h
  rw [Finset.sum_comm]
  unfold dprod at t h1 ⊢
  linarith only [h,k,t,h1]

#print axioms norm_penalty
end MIPStar.Connes.BinaryScore

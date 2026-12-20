import Connes.LowerBd.Forms

/-!
# Cauchy bounds for squared seminorms and signed binary effects
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {T : H →L[ℂ] H}

theorem bil_sub (T : H →L[ℂ] H) (u v z : H) :
    bil T u (v - z) = bil T u v - bil T u z := by
  rw [bil, map_sub, inner_sub_right, Complex.sub_re]
  rfl

theorem sum_bil_op {ι : Type*} [Fintype ι] (F : ι → H →L[ℂ] H) (u v : H) :
    ∑ i, bil (F i) u v = bil (∑ i, F i) u v := by
  simp only [bil, ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]

theorem young (ht : T.IsPositive) (u v : H) (r : ℝ) :
    2*r*bil T u v ≤ sq T u + r^2*sq T v := by
  have h := sq_pos ht (u - (r : ℂ) • v)
  rw [sq_sub ht, sq_smul, bil_smul] at h
  linarith only [h]

/-- The signed observable for an effect. -/
def signed (P : H →L[ℂ] H) : H →L[ℂ] H := P + P - 1

theorem signed_apply (P : H →L[ℂ] H) (u : H) : signed P u = P u + P u - u := rfl

theorem signed_symm {P : H →L[ℂ] H} (p : Effect P) (e : Commute P T) (u v : H) :
    bil T (signed P u) v = bil T u (signed P v) := by
  have h : P (T v) = T (P v) := congrArg (fun S : H →L[ℂ] H => S v) e.eq
  simp only [bil, signed_apply, map_sub, map_add, inner_sub_left, inner_add_left,
    inner_sub_right, inner_add_right, p.pos.inner_left_eq_inner_right, h]

variable [CompleteSpace H]

theorem signed_contraction {P : H →L[ℂ] H} (p : Effect P) (ht : T.IsPositive)
    (e : Commute P T) (u : H) : sq T (signed P u) ≤ sq T u := by
  have he : bil T u (P u) = sq (P*T) u := by rw [e.eq]; rfl
  rw [signed_apply, sq_sub ht, sq_add ht, bil_symm ht (P u + P u) u,
    bil_add, he]
  have h := p.sandwich ht e u
  unfold sq at *
  linarith only [h]

/-- Symmetry and contraction in a possibly degenerate positive form. -/
structure Good (T X : H →L[ℂ] H) : Prop where
  symm : ∀ u v, bil T (X u) v = bil T u (X v)
  contract : ∀ u, sq T (X u) ≤ sq T u

theorem signed_good {P : H →L[ℂ] H} (p : Effect P) (ht : T.IsPositive)
    (e : Commute P T) : Good T (signed P) :=
  ⟨signed_symm p e, signed_contraction p ht e⟩

end
end MIPStar.LowerBd

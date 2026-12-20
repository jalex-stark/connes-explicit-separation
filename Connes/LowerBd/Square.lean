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

theorem bil_neg (T : H →L[ℂ] H) (u v : H) : bil T u (-v) = -bil T u v := by
  rw [bil, map_neg, inner_neg_right, Complex.neg_re]
  rfl

theorem sq_neg (T : H →L[ℂ] H) (v : H) : sq T (-v) = sq T v := by
  simp only [sq, bil, map_neg, inner_neg_left, inner_neg_right, neg_neg]

theorem sum_bil_op {ι : Type*} [Fintype ι] (F : ι → H →L[ℂ] H) (u v : H) :
    ∑ i, bil (F i) u v = bil (∑ i, F i) u v := by
  simp only [bil, ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]

theorem bil_finset {ι : Type*} (s : Finset ι) (T : H →L[ℂ] H) (u : H) (v : ι → H) :
    ∑ i ∈ s, bil T u (v i) = bil T u (∑ i ∈ s, v i) := by
  simp only [bil, map_sum, inner_sum, Complex.re_sum]

theorem young (ht : T.IsPositive) (u v : H) (r : ℝ) :
    2*r*bil T u v ≤ sq T u + r^2*sq T v := by
  have h := sq_pos ht (u - (r : ℂ) • v)
  rw [sq_sub ht, sq_smul, bil_smul] at h
  linarith only [h]

/-- A vector and three more terms. -/
theorem plus_three {ι : Type*} (ht : T.IsPositive) {s : Finset ι} (hs : s.card = 3)
    (u : H) (v : ι → H) :
    sq T (u + ∑ i ∈ s, v i) ≤ 4 * (sq T u + ∑ i ∈ s, sq T (v i)) := by
  let w := u + ∑ i ∈ s, v i
  have h := sum_le_sum (s := s) fun i _ => young ht w (v i) 4
  rw [← mul_sum, bil_finset, sum_add_distrib, sum_const, nsmul_eq_mul, hs, ← mul_sum] at h
  have e : sq T w = bil T w u + bil T w (∑ i ∈ s, v i) := (bil_add T w _ _)
  change sq T w ≤ _
  norm_num at h
  linarith only [h, e, young ht w u 4]

theorem sum_three {ι : Type*} (ht : T.IsPositive) {s : Finset ι} (hs : s.card = 3)
    (v : ι → H) : sq T (∑ i ∈ s, v i) ≤ 3 * ∑ i ∈ s, sq T (v i) := by
  have h := sum_le_sum (s := s) fun i _ => young ht (∑ j ∈ s, v j) (v i) 3
  rw [← mul_sum, bil_finset, sum_add_distrib, sum_const, nsmul_eq_mul, hs, ← mul_sum] at h
  norm_num at h
  unfold sq at *
  linarith only [h]

theorem compare (ht : T.IsPositive) (h d : H) :
    sq T h - sq T d ≤ (1/320) * sq T h + 320 * sq T (h-d) := by
  have a := young ht h (h-d) 320
  rw [bil_sub, sq_sub ht] at a
  rw [sq_sub ht]
  have b := sq_pos ht (h - d)
  rw [sq_sub ht] at b
  unfold sq at *
  linarith only [a, b]

/-- The signed observable for an effect. -/
def signed (P : H →L[ℂ] H) : H →L[ℂ] H := P + P - 1

theorem signed_apply (P : H →L[ℂ] H) (u : H) : signed P u = P u + P u - u := rfl

theorem signed_plus (P : H →L[ℂ] H) (u : H) :
    u + signed P u = P u + P u := by rw [signed_apply]; abel

theorem signed_comm {P : H →L[ℂ] H} (e : Commute P T) : Commute (signed P) T :=
  (e.add_left e).sub_left (Commute.one_left T)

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

theorem signed_failure {P : H →L[ℂ] H} (p : Effect P) (ht : T.IsPositive)
    (e : Commute P T) (u : H) :
    sq T (u + signed P u) ≤ 4 * sq (P*T) u := by
  rw [signed_plus]
  linarith only [sq_two ht (P u) (P u), p.sandwich ht e u]

/-- Symmetry and contraction in a possibly degenerate positive form. -/
structure Good (T X : H →L[ℂ] H) : Prop where
  symm : ∀ u v, bil T (X u) v = bil T u (X v)
  contract : ∀ u, sq T (X u) ≤ sq T u

theorem signed_good {P : H →L[ℂ] H} (p : Effect P) (ht : T.IsPositive)
    (e : Commute P T) : Good T (signed P) :=
  ⟨signed_symm p e, signed_contraction p ht e⟩

end
end MIPStar.LowerBd

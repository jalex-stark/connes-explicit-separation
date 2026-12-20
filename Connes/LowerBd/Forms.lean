import LeanMipstar.Game.Basic

/-!
# Positive forms for commuting strategies

All arguments are for positive contractions on general Hilbert spaces.
-/

namespace MIPStar.LowerBd

open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real bilinear form of an operator. -/
def bil (T : H →L[ℂ] H) (u v : H) : ℝ := (⟪u, T v⟫_ℂ).re

/-- Squared seminorm for a positive operator. -/
def sq (T : H →L[ℂ] H) (u : H) : ℝ := bil T u u

theorem sq_id (u : H) : sq 1 u = ‖u‖ ^ 2 := by
  exact inner_self_eq_norm_sq (𝕜 := ℂ) u

theorem sq_pos {T : H →L[ℂ] H} (h : T.IsPositive) (u : H) : 0 ≤ sq T u :=
  h.re_inner_nonneg_right u

theorem sq_sum {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) (u : H) :
    ∑ i, sq (T i) u = sq (∑ i, T i) u := by
  simp only [sq, bil, ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]

theorem bil_sum {ι : Type*} [Fintype ι] (T : H →L[ℂ] H) (u : H) (v : ι → H) :
    ∑ i, bil T u (v i) = bil T u (∑ i, v i) := by
  simp only [bil, map_sum, inner_sum, Complex.re_sum]

theorem bil_symm {T : H →L[ℂ] H} (h : T.IsPositive) (u v : H) :
    bil T u v = bil T v u := by
  unfold bil
  rw [← h.inner_left_eq_inner_right, ← inner_conj_symm, Complex.conj_re]

theorem bil_add (T : H →L[ℂ] H) (u v z : H) :
    bil T u (v + z) = bil T u v + bil T u z := by
  rw [bil, map_add, inner_add_right, Complex.add_re]
  rfl

theorem bil_smul (T : H →L[ℂ] H) (u v : H) (t : ℝ) :
    bil T u ((t : ℂ) • v) = t * bil T u v := by
  simp only [bil, map_smul, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem sq_smul (T : H →L[ℂ] H) (u : H) (t : ℝ) :
    sq T ((t : ℂ) • u) = t ^ 2 * sq T u := by
  simp only [sq, bil, map_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq, pow_two,
    mul_assoc]

theorem sq_add {T : H →L[ℂ] H} (h : T.IsPositive) (u v : H) :
    sq T (u + v) = sq T u + sq T v + 2 * bil T u v := by
  unfold sq
  rw [bil_add, bil_symm h (u + v) u, bil_symm h (u + v) v, bil_add, bil_add, bil_symm h v u]
  ring

theorem sq_sub {T : H →L[ℂ] H} (h : T.IsPositive) (u v : H) :
    sq T (u - v) = sq T u + sq T v - 2 * bil T u v := by
  have e : u - v = u + ((-1 : ℝ) : ℂ) • v := by simp [sub_eq_add_neg]
  rw [e, sq_add h, sq_smul, bil_smul]
  ring

theorem sq_two {T : H →L[ℂ] H} (h : T.IsPositive) (u v : H) :
    sq T (u + v) ≤ 2 * (sq T u + sq T v) := by
  have k := sq_pos h (u - v)
  rw [sq_sub h] at k
  rw [sq_add h]
  linarith only [k]

variable [CompleteSpace H]

theorem positive_one : (1 : H →L[ℂ] H).IsPositive :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mp zero_le_one

theorem sq_mono {T S : H →L[ℂ] H} (h : T ≤ S) (v : H) : sq T v ≤ sq S v := by
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr h)
  have hx := sq_pos hp v
  simp only [sq, bil, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re] at hx
  exact sub_nonneg.mp hx

/-- Conditions on one positive contraction. -/
structure Effect (P : H →L[ℂ] H) : Prop where
  pos : P.IsPositive
  le : P ≤ 1

variable {P F : H →L[ℂ] H}

theorem Effect.prod (p : Effect P) (f : F.IsPositive) (e : Commute P F) :
    (P * F).IsPositive := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mp
  exact Commute.mul_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr p.pos)
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr f) e

theorem Effect.prod_le (p : Effect P) (f : F.IsPositive) (e : Commute P F) :
    P * F ≤ F := by
  have h := Commute.mul_nonneg (sub_nonneg.mpr p.le)
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr f) ((Commute.one_left F).sub_left e)
  rwa [sub_mul, one_mul, sub_nonneg] at h

/-- Sandwiching a commuting positive form by an effect costs at most one power. -/
theorem Effect.sandwich (p : Effect P) (f : F.IsPositive) (e : Commute P F) (u : H) :
    sq F (P u) ≤ sq (P * F) u := by
  have h := p.prod_le (p.prod f e) ((Commute.refl P).mul_right e)
  have eq : P (F u) = F (P u) := congrArg (fun T : H →L[ℂ] H => T u) e.eq
  apply le_trans _ (sq_mono h u)
  apply le_of_eq
  change (⟪P u, F (P u)⟫_ℂ).re = (⟪u, P (P (F u))⟫_ℂ).re
  rw [p.pos.inner_left_eq_inner_right, eq]

theorem Effect.contract (p : Effect P) (u : H) : sq 1 (P u) ≤ sq P u := by
  simpa only [mul_one] using p.sandwich positive_one (Commute.one_right P) u

theorem Effect.affine (p : Effect P) (f : F.IsPositive) (e : Commute P F)
    (u : H) {s : ℝ} (hs : 0 ≤ s) :
    sq F (u + (s : ℂ) • P u) ≤ (1+s)^2 * sq F u := by
  have hb : bil F u (P u) = sq (P * F) u := by rw [e.eq]; rfl
  have h := (p.sandwich f e u).trans (sq_mono (p.prod_le f e) u)
  rw [sq_add f, sq_smul, bil_smul, hb]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s),
    mul_le_mul_of_nonneg_left (sq_mono (p.prod_le f e) u) hs]

/-- One POVM, indexed independently of the other measurements. -/
structure Row (A : Type*) [Fintype A] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  op : A → H →L[ℂ] H
  pos : ∀ a, (op a).IsPositive
  total : ∑ a, op a = 1

variable {A : Type*} [Fintype A] (R : Row A H)

theorem Row.effect (a : A) : Effect (R.op a) := by
  refine ⟨R.pos a, ?_⟩
  rw [← R.total]
  exact Finset.single_le_sum (fun a _ =>
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (R.pos a)) (Finset.mem_univ a)

theorem Row.sum_apply (u : H) : ∑ a, R.op a u = u := by
  rw [← ContinuousLinearMap.sum_apply, R.total]
  rfl

theorem Row.energy (u : H) : ∑ a, sq 1 (R.op a u) ≤ sq 1 u := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => (R.effect a).contract u
  rwa [sq_sum, R.total] at h

end
end MIPStar.LowerBd

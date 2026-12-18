module

public import scratch.connes.Refine.Channel
public import scratch.connes.Refine.Numbers

/-!
# Variance at the trace-adjoint composition

Complete the square at T X − F X. The idempotence error F X − F² X
is controlled on the whole family by applying both sign estimates
successively. No operator-norm approximation to an idempotent is used.
-/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {b : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Channel

variable (a : Channel U b)

noncomputable def variance (X : CMatrix d) : ℝ :=
  (normalizedTrace (X * X)).re - (normalizedTrace (X * a.symm X)).re

theorem dual_square {X Y : CMatrix d} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    2 * (normalizedTrace (X * a.F Y)).re ≤
      (normalizedTrace (X * a.symm X)).re + (normalizedTrace (Y * Y)).re := by
  have he := sq_nonneg (hsNorm (a.T X - Y))
  rw [hsNorm_sub_sq_selfAdjoint (a.pos' _ hx).isSelfAdjoint hy.isSelfAdjoint] at he
  rw [symm_apply, a.pairing, a.pairing]
  linarith only [he]

variable [NeZero d]

theorem variance_le {X : CMatrix d} (hx : 0 ≤ X) :
    a.variance X ≤ hsNorm (X - a.F X)^2 + 2 * (hsNorm X * hsNorm (a.F X - a.F (a.F X))) := by
  have h := a.dual_square hx (a.pos _ hx)
  have hp := (le_abs_self _).trans (abs_normalizedTrace_pairing_re_le X (a.F X - a.F (a.F X)))
  rw [hx.isSelfAdjoint.star_eq, mul_sub, normalizedTrace_sub, Complex.sub_re] at hp
  rw [variance, hsNorm_sub_sq_selfAdjoint hx.isSelfAdjoint (a.pos _ hx).isSelfAdjoint]
  linarith only [h, hp]

theorem distance_sum (X : ι → CMatrix d) (hp : ∀ i, 0 ≤ X i) (hu : (∑ i, X i) ≤ 1) :
    (∑ i, hsNorm (X i - a.F (X i))^2) ≤
      2 * 1024^2 * (∑ i, matrixCoordinateEnergy U (X i)) + 2 * b^2 := by
  have hd := (SmoothCover.smooth_effects U a.F a.defect X hp hu).2
  rw [gap_inverse] at hd
  have he := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => matrixCoordinateEnergy_nonneg U (X i)))
  linarith only [(Real.sqrt_le_iff.mp hd).2, he,
    sq_nonneg (1024 * Real.sqrt (∑ i, matrixCoordinateEnergy U (X i)) - b)]

theorem idempotence_sum (X : ι → CMatrix d) (hp : ∀ i, 0 ≤ X i) (hu : (∑ i, X i) ≤ 1) :
    Real.sqrt (∑ i, hsNorm (a.F (X i) - a.F (a.F (X i)))^2) ≤ (1024+1)*b := by
  have hz : (∑ i, a.F (X i)) ≤ 1 := by
    have he := a.pos _ (sub_nonneg.mpr hu)
    rwa [map_sub, a.unital, map_sum, sub_nonneg] at he
  have he := (SmoothCover.smooth_effects U a.F a.defect X hp hu).1
  have hm := (SmoothCover.smooth_effects U a.F a.defect
    (fun i => a.F (X i)) (fun i => a.pos _ (hp i)) hz).2
  rw [gap_inverse] at hm
  linarith only [hm, (Real.sqrt_le_iff.mpr ⟨a.defect.beta_nonneg, he⟩)]

omit [DecidableEq ι] in
private theorem family_norm (X : ι → CMatrix d) (hp : ∀ i, 0 ≤ X i)
    (hu : (∑ i, X i) ≤ 1) : Real.sqrt (∑ i, hsNorm (X i)^2) ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one, ?_⟩
  have ht := normalizedTrace_re_mono hu
  rw [normalizedTrace_one, Complex.one_re, normalizedTrace_sum, Complex.re_sum] at ht
  rw [one_pow]
  refine le_trans (Finset.sum_le_sum ?_) ht
  intro i _
  have hx := (Finset.single_le_sum (f := X) (fun i _ => hp i) (Finset.mem_univ i)).trans hu
  have hi := normalizedTrace_mul_re_mono (hp i) hx
  rw [mul_one] at hi
  have he := congrArg Complex.re (normalizedTrace_gram (X i))
  rw [(hp i).isSelfAdjoint.star_eq, Complex.ofReal_re] at he
  exact he.symm.le.trans hi

theorem variance_sum (X : ι → CMatrix d) (hp : ∀ i, 0 ≤ X i) (hu : (∑ i, X i) ≤ 1) :
    (∑ i, a.variance (X i)) ≤
      (2*1024^2 * (∑ i, matrixCoordinateEnergy U (X i)) + 2*b^2) + 2*((1024+1)*b) := by
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a.variance_le (hp i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  refine hm.trans (add_le_add (a.distance_sum X hp hu) (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (family_norm X hp hu)).trans
    (a.idempotence_sum X hp hu)

end Channel

end MIPStar.Connes.Refine

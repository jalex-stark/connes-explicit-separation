module

public import Connes.QuickMatch.Pooled

@[expose] public section
/-!
# Centered fourth moments at the shorter mixing time

This refines the fourth moment step of Gao–Yu–Zhi,
Analysis/MatrixUCPCornerMoments and MatrixUCPRectangularMoments,
revision 714041680d5a7125d0f475d63241e433fce65713.
Subtract the identity of the corner before applying its mixing
bound. The uncertainty then costs only a constant factor on the
eigenvalue defect, even for arbitrarily small defect.
-/
namespace MIPStar.Connes.ShortPole

open ThomGame.Analysis Bands
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

structure Frame (m : ℕ) (I : Type) [NeZero m] [Fintype I] [DecidableEq I] where
  F : CMatrix m →CP CMatrix m
  E : I → CMatrix m
  one : F 1 = 1
  trace : ∀ Z, normalizedTrace (F Z) = normalizedTrace Z
  pair : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y)
  positive : ∀ X, 0 ≤ (normalizedTrace (star X * F X)).re
  projection : ∀ i, IsStarProjection (E i)
  nonzero : ∀ i, E i ≠ 0
  module_map : ∀ A X B, A ∈ matrixPartitionScalarAlgebra E → B ∈ matrixPartitionScalarAlgebra E →
    F (A * X * B) = A * F X * B
  mixing : matrixScalarMixingError E F.toLinearMap ≤ 1/64

variable (t : Frame m I)

theorem Frame.fixes (i : I) : t.F (t.E i) = t.E i :=
  matrixBimodule_fixes_projection t.F.toLinearMap t.one t.E t.module_map i

theorem Frame.invariant (i j : I) :
    ∀ X ∈ matrixRectangleSubmodule (t.E i) (t.E j),
      t.F.toLinearMap X ∈ matrixRectangleSubmodule (t.E i) (t.E j) :=
  matrixBimodule_rectangle_invariant (matrixPartitionScalarAlgebra t.E) t.F.toLinearMap
    t.module_map _ _ (matrixPartitionScalarAlgebra_projection_mem t.E i)
    (matrixPartitionScalarAlgebra_projection_mem t.E j)

theorem Frame.mix (i : I) (Y : CMatrix m) (hl : t.E i * Y = Y) (hr : Y * t.E i = Y) :
    hsNorm (t.F Y - (normalizedTrace Y / normalizedTrace (t.E i)) • t.E i) ≤ 1/64 * hsNorm Y :=
  (matrixScalarMixingError_hsNorm_le t.E t.F.toLinearMap i Y hl hr).trans
    (mul_le_mul_of_nonneg_right t.mixing (hsNorm_nonneg _))

theorem centered (i : I) (Y : CMatrix m) (hy : 0 ≤ Y)
    (hl : t.E i * Y = Y) (hr : Y * t.E i = Y) (ht : normalizedTrace Y = normalizedTrace (t.E i))
    (c : ℝ) (ho : (c:ℂ) • Y ≤ t.F Y) :
    (c - 1/64) * hsNorm Y^2 ≤ 63/64 * (normalizedTrace Y).re := by
  have hp := (t.projection i).isIdempotentElem.eq
  have hs := (t.projection i).isSelfAdjoint.star_eq
  have hn := t.mix i (Y-t.E i) (by rw [mul_sub,hl,hp]) (by rw [sub_mul,hr,hp])
  rw [map_sub,t.fixes,normalizedTrace_sub,ht,sub_self,zero_div,zero_smul,sub_zero] at hn
  have h := (le_abs_self _).trans
    ((abs_normalizedTrace_pairing_re_le (Y-t.E i) (t.F Y-t.E i)).trans
      (mul_le_mul_of_nonneg_left hn (hsNorm_nonneg _)))
  have hfy := t.pair (t.E i) Y
  rw [t.fixes,hs,hl] at hfy
  rw [star_sub,hy.isSelfAdjoint.star_eq,hs,sub_mul,mul_sub,mul_sub,hp,hr,
    normalizedTrace_sub,normalizedTrace_sub,normalizedTrace_sub,← hfy,← ht,
    sub_self,sub_zero,Complex.sub_re,mul_left_comm,← sq,hsNorm_sub_sq,
    hy.isSelfAdjoint.star_eq,hr,hsNorm_projection_sq (t.projection i),← ht] at h
  have hm := normalizedTrace_mul_re_mono hy ho
  have hsq : (normalizedTrace (Y * Y)).re = hsNorm Y^2 := by
    simpa only [hy.isSelfAdjoint.star_eq,Complex.ofReal_re] using congrArg Complex.re (normalizedTrace_gram Y)
  rw [mul_smul_comm,normalizedTrace_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hsq] at hm
  linarith only [h,hm]

variable {t} {i j : I} {X : CMatrix m} {b r : ℝ}

theorem corner (hr : X*t.E j = X) (ht : normalizedTrace (star X * X) = normalizedTrace (t.E j))
    (he : t.F X = (b:ℂ) • X) (hh : 1-8/9*r ≤ b) (h₀ : 0 ≤ r) :
    (1-15/8*r) * hsNorm (star X * X)^2 ≤ hsNorm X^2 := by
  have hs : t.E j * star X = star X := by
    simpa only [star_mul,(t.projection j).isSelfAdjoint.star_eq] using congrArg star hr
  have h := centered t j (star X * X) (star_mul_self_nonneg X) (by rw [← mul_assoc,hs])
    (by rw [mul_assoc,hr]) ht (b^2) (matrixUCP_eigenvector_gram_le t.F t.one b X he)
  rw [normalizedTrace_gram,Complex.ofReal_re] at h
  have hc : 63/64*(1-15/8*r) ≤ b^2-1/64 := by nlinarith only [hh,h₀,sq_nonneg (1-b)]
  linarith only [h,mul_le_mul_of_nonneg_right hc (sq_nonneg (hsNorm (star X * X)))]

theorem fourth (hl : t.E i*X = X) (hr : X*t.E j = X)
    (hm : hsNorm X^2 = max (mass (t.E i)) (mass (t.E j)))
    (he : t.F X = (b:ℂ) • X) (hh : 1-8/9*r ≤ b) (h₀ : 0 ≤ r) :
    (1-15/8*r) * hsNorm (star X * X)^2 ≤ hsNorm X^2 := by
  rcases le_total (mass (t.E i)) (mass (t.E j)) with h|h
  · apply corner hr _ he hh h₀
    rw [normalizedTrace_gram,hm,max_eq_right h,mass,normalizedTrace_selfAdjoint_real
      (t.projection j).isSelfAdjoint]
  have hs : star X * t.E i = star X := by
    simpa only [star_mul,(t.projection i).isSelfAdjoint.star_eq] using congrArg star hl
  have ht : normalizedTrace (star (star X) * star X) = normalizedTrace (t.E i) := by
    rw [star_star,normalizedTrace_mul_comm,normalizedTrace_gram,hm,max_eq_left h,mass,
      normalizedTrace_selfAdjoint_real (t.projection i).isSelfAdjoint]
  have hF : t.F (star X) = (b:ℂ) • star X := by
    rw [completelyPositiveMap_star,he,star_smul,Complex.star_def,Complex.conj_ofReal]
  have hc := corner hs ht hF hh h₀
  rw [star_star,hsNorm_mul_star_eq_star_mul,show hsNorm (star X) = hsNorm X
    from hsNorm_conjTranspose X] at hc
  exact hc

theorem sharp_fourth (hl : t.E i*X = X) (hr : X*t.E j = X)
    (hm : hsNorm X^2 = max (mass (t.E i)) (mass (t.E j)))
    (he : t.F X = (b:ℂ) • X) (hh : 1-8/9*r ≤ b) (h₀ : 0 ≤ r) (hs : r ≤ 1/32) :
    hsNorm (star X * X)^2 ≤ (1+2*r) * hsNorm X^2 := by
  have ha := fourth hl hr hm he hh h₀
  have ht : 1 ≤ (1+2*r)*(1-15/8*r) := by nlinarith only [h₀,hs]
  have hd := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+2*r by positivity)
  rw [← mul_assoc] at hd
  exact le_trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right ht (sq_nonneg (hsNorm (star X * X)))) hd

end
end MIPStar.Connes.ShortPole

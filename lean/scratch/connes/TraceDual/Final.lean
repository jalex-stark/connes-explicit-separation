import scratch.connes.AltPort.MatrixUCPTraceBounds
import scratch.connes.AltPort.MatrixConditionalExpectation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The finite trace dual of a matrix channel, via the Hilbert-space
adjoint. Positivity uses the negative-part argument of Gao–Yu–Zhi,
ThomGame/Analysis/MatrixConditionalExpectation.lean at revision
714041680d5a7125d0f475d63241e433fce65713, here for any trace-positive
pairing with a self-adjoint matrix. -/

namespace MIPStar.Connes.TraceDual

open AltPort
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ} [NeZero d]

theorem trace_ext {A B : CMatrix d}
    (h : ∀ Y, normalizedTrace (A * Y) = normalizedTrace (B * Y)) : A = B := by
  have he : normalizedTrace (star (A-B) * (A-B)) = 0 := by
    rw [normalizedTrace_mul_comm,sub_mul,normalizedTrace_sub,h,sub_self]
  rw [normalizedTrace_gram,Complex.ofReal_eq_zero,sq_eq_zero_iff,hsNorm_eq_zero_iff] at he
  exact sub_eq_zero.mp he

theorem nonneg_of_trace {A : CMatrix d} (ha : IsSelfAdjoint A)
    (h : ∀ Y, 0 ≤ Y → 0 ≤ normalizedTrace (A * Y)) : 0 ≤ A := by
  have hp := h A⁻ (CFC.negPart_nonneg A)
  have hn : A⁻ * A = 0 - star A⁻ * A⁻ := by
    calc
      _ = A⁻ * (A⁺ - A⁻) := congrArg (A⁻ * ·) (CFC.posPart_sub_negPart A ha).symm
      _ = _ := by rw [mul_sub,CFC.negPart_mul_posPart,(CFC.negPart_nonneg A).isSelfAdjoint.star_eq]
  rw [normalizedTrace_mul_comm,hn,normalizedTrace_sub,normalizedTrace_zero,
    normalizedTrace_gram] at hp
  have t := (Complex.nonneg_iff.mp hp).1
  simp only [Complex.sub_re,Complex.zero_re,Complex.ofReal_re] at t
  have e : hsNorm A⁻ ^ 2 = 0 := by linarith only [t,sq_nonneg (hsNorm A⁻)]
  exact (CFC.negPart_eq_zero_iff A ha).mp ((hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp e))

def dual (F : CMatrix d →ₗ[ℂ] CMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d :=
  (finiteMatrixHilbertEquiv d).symm.toLinearMap.comp
    ((LinearMap.adjoint (matrixMapHilbert F).toLinearMap).comp
      (finiteMatrixHilbertEquiv d).toLinearMap)

theorem star_pairing (F : CMatrix d →ₗ[ℂ] CMatrix d) (X Y : CMatrix d) :
    normalizedTrace (star (dual F X) * Y) = normalizedTrace (star X * F Y) := by
  exact LinearMap.adjoint_inner_left (matrixMapHilbert F).toLinearMap
    (finiteMatrixHilbertEquiv d Y) (finiteMatrixHilbertEquiv d X)

theorem pairing (Φ : CMatrix d →CP CMatrix d) (X Y : CMatrix d) :
    normalizedTrace (X * Φ Y) = normalizedTrace (dual Φ.toLinearMap X * Y) := by
  have e := congrArg star (star_pairing Φ.toLinearMap X (star Y))
  change star (normalizedTrace (star (dual Φ.toLinearMap X) * star Y)) =
    star (normalizedTrace (star X * Φ (star Y))) at e
  rw [← normalizedTrace_star,← normalizedTrace_star,map_star,star_mul,star_mul,
    star_star,star_star,star_star,star_star] at e
  rw [normalizedTrace_mul_comm, normalizedTrace_mul_comm (dual Φ.toLinearMap X)]
  exact e.symm

theorem exists_trace_dual (Φ : CMatrix d →CP CMatrix d) (hu : Φ 1 = 1)
    (ht : ∀ X, normalizedTrace (Φ X) = normalizedTrace X) :
    ∃ T : CMatrix d →ₗ[ℂ] CMatrix d,
      (∀ X Y, normalizedTrace (X * Φ Y) = normalizedTrace (T X * Y)) ∧
      T 1 = 1 ∧ (∀ X, normalizedTrace (T X) = normalizedTrace X) ∧
      ∀ X, 0 ≤ X → 0 ≤ T X := by
  refine ⟨dual Φ.toLinearMap,pairing Φ,?_,?_,?_⟩
  · apply trace_ext
    intro Y
    rw [← pairing,one_mul,one_mul,ht]
  · intro X
    simpa only [hu,mul_one] using (pairing Φ X 1).symm
  · intro X hx
    apply nonneg_of_trace
    · apply trace_ext
      intro Y
      rw [star_pairing,hx.isSelfAdjoint.star_eq,← pairing]
      rfl
    · intro Y hy
      rw [← pairing]
      exact normalizedTrace_mul_nonneg X (Φ Y) hx (map_nonneg Φ hy)

#print axioms exists_trace_dual
end
end MIPStar.Connes.TraceDual

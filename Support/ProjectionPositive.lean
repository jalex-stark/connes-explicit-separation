module

public import Support.ProjectionSupport

/-! # Trace of the positive part -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {d : ℕ}

theorem matrix_posPart_eq_cfc (A : CMatrix d) : A⁺ = cfc (fun t : ℝ => max t 0) A := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc (hf0 := by simp)]
  rfl

theorem matrix_one_sub_posPart_cfc {S : CMatrix d} (hS : IsSelfAdjoint S)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (1 - cfc f S)⁺ = cfc (fun t => max (1 - f t) 0) S := by
  rw [matrix_posPart_eq_cfc]
  have h : cfc (fun x ↦ 1 - f x) S = 1 - cfc f S := by
    rw [cfc_sub (fun _ : ℝ ↦ 1) f S continuousOn_const hf.continuousOn, cfc_const_one ℝ S hS]
  rw [← h]
  exact (cfc_comp (fun t : ℝ ↦ max t 0) (fun x ↦ 1 - f x) S hS
    (continuous_id'.max continuous_const).continuousOn
    (continuous_const.sub hf).continuousOn).symm

private theorem trace_posPart_upper {A : CMatrix d} (hA : IsSelfAdjoint A)
    {R : CMatrix d} (hr : 0 ≤ R) (hle : R ≤ 1) :
    (normalizedTrace (A * R)).re ≤ (normalizedTrace A⁺).re := by
  rw [normalizedTrace_mul_comm A]
  apply (normalizedTrace_mul_re_mono hr (CFC.le_posPart hA)).trans
  rw [normalizedTrace_mul_comm R]
  simpa only [mul_one] using normalizedTrace_mul_re_mono (CFC.posPart_nonneg A) hle

/-- The support projection of the positive part attains the upper bound. -/
theorem normalizedTrace_posPart_variational {A : CMatrix d} (hA : Matrix.IsHermitian A) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧
      (normalizedTrace (A * Q)).re = (normalizedTrace A⁺).re ∧
      ∀ R : CMatrix d, 0 ≤ R → R ≤ 1 → (normalizedTrace (A * R)).re ≤ (normalizedTrace (A * Q)).re := by
  let Q := matrixRealSupport A⁺
  have hp := (CFC.posPart_nonneg A).isSelfAdjoint.isHermitian
  have hn : A⁻ * Q = 0 := by
    unfold Q
    rw [← mul_matrixRealInv hp, ← mul_assoc, CFC.negPart_mul_posPart, zero_mul]
  have h : A * Q = A⁺ := by
    have he := congrArg (· * Q) (CFC.posPart_sub_negPart A hA.isSelfAdjoint)
    change (A⁺ - A⁻) * Q = A * Q at he
    rw [sub_mul, hn, sub_zero, mul_matrixRealSupport hp] at he
    exact he.symm
  refine ⟨Q, matrixRealSupport_isStarProjection _, by rw [h], ?_⟩
  intro R hR hR'
  rw [h]
  exact trace_posPart_upper hA.isSelfAdjoint hR hR'

theorem normalizedTrace_posPart_add_le {A B : CMatrix d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (normalizedTrace (A + B)⁺).re ≤ (normalizedTrace A⁺).re + (normalizedTrace B⁺).re := by
  obtain ⟨q, hq, h, _⟩ := normalizedTrace_posPart_variational (hA.add hB).isHermitian
  rw [← h, add_mul, normalizedTrace_add, Complex.add_re]
  exact add_le_add (trace_posPart_upper hA hq.nonneg hq.le_one)
    (trace_posPart_upper hB hq.nonneg hq.le_one)

theorem normalizedTrace_posPart_sum_le {ι : Type*} (s : Finset ι) (A : ι → CMatrix d)
    (hA : ∀ i ∈ s, IsSelfAdjoint (A i)) :
    (normalizedTrace (∑ i ∈ s, A i)⁺).re ≤ ∑ i ∈ s, (normalizedTrace (A i)⁺).re := by
  have hs : IsSelfAdjoint (∑ i ∈ s, A i) := by
    show star _ = _
    rw [star_sum]
    exact sum_congr rfl fun i hi ↦ (hA i hi).star_eq
  obtain ⟨q, hq, h, _⟩ := normalizedTrace_posPart_variational hs.isHermitian
  rw [← h, Finset.sum_mul, normalizedTrace_sum, Complex.re_sum]
  exact sum_le_sum fun i hi ↦ trace_posPart_upper (hA i hi) hq.nonneg hq.le_one

end MIPStar.Connes.MatrixKit

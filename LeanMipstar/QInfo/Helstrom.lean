module

public import LeanMipstar.QInfo.TraceNorm
public import LeanMipstar.Game.Defs

@[expose] public section
/-!
# Helstrom's characterization of the trace norm and POVM distinguishability

* `two_trace_mul_sub_le_traceNorm`: for Hermitian `A` and `0 ≤ Q ≤ 1`,
  `2 Re Tr(Q A) - Re Tr A ≤ ‖A‖₁`.
* `exists_projection_traceNorm_eq`: equality is attained at a projection `Q`.
* `sum_abs_povm_sub_le_traceNorm`: a POVM's outcome distributions on `ρ`, `σ` are at
  total-variation (ℓ¹) distance at most `‖ρ - σ‖₁`.
-/

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false

noncomputable section

namespace MIPStar.QInfo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
lemma PosSemidef.trace_mul_nonneg {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (hP.mul_mul_conjTranspose_same B).trace_nonneg

/-- **Helstrom bound**: for Hermitian `A` and `0 ≤ Q ≤ 1`, `2 Re Tr(Q A) - Re Tr A ≤ ‖A‖₁`. -/
theorem two_trace_mul_sub_le_traceNorm {A Q : Matrix n n ℂ} (hA : A.IsHermitian)
    (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) :
    2 * (Q * A).trace.re - A.trace.re ≤ traceNorm A := by
  have hsa : IsSelfAdjoint A := hA
  have hX : (CFC.abs A + A).PosSemidef := by
    rw [CFC.abs_add_self A hsa]
    exact (smul_nonneg (by norm_num) (CFC.posPart_nonneg A)).posSemidef
  have hY : (CFC.abs A - A).PosSemidef := by
    rw [CFC.abs_sub_self A hsa]
    exact (smul_nonneg (by norm_num) (CFC.negPart_nonneg A)).posSemidef
  have h1 := PosSemidef.trace_mul_nonneg hQ1 hX
  have h2 := PosSemidef.trace_mul_nonneg hQ hY
  have key : ((1 - Q) * (CFC.abs A + A)).trace + (Q * (CFC.abs A - A)).trace
      = (traceNorm A : ℂ) + A.trace - 2 * (Q * A).trace := by
    rw [← trace_abs]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, trace_add,
      trace_sub]
    ring
  have h3 : (0 : ℂ) ≤ (traceNorm A : ℂ) + A.trace - 2 * (Q * A).trace := key ▸ add_nonneg h1 h2
  have := (Complex.nonneg_iff.1 h3).1
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re] at this
  norm_num at this
  linarith

/-- **Helstrom**: for Hermitian `A` the bound `2 Re Tr(Q A) - Re Tr A ≤ ‖A‖₁` is attained at the
projection `Q` onto the nonnegative eigenspace of `A`. -/
theorem exists_projection_traceNorm_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ Q : Matrix n n ℂ, Q.PosSemidef ∧ (1 - Q).PosSemidef ∧ Q * Q = Q ∧
      2 * (Q * A).trace.re - A.trace.re = traceNorm A := by
  set W : Matrix n n ℂ := hA.eigenvectorUnitary.1
  have hWu : W ∈ unitary (Matrix n n ℂ) := hA.eigenvectorUnitary.2
  have hWW : star W * W = 1 := Unitary.star_mul_self_of_mem hWu
  have hWW' : W * star W = 1 := Unitary.mul_star_self_of_mem hWu
  set l := hA.eigenvalues
  have conj : ∀ f : ℝ → ℝ, hA.cfc f = W * diagonal (fun i => ((f (l i) : ℝ) : ℂ)) * star W := by
    intro f; rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hAc : A = W * diagonal (fun i => ((l i : ℝ) : ℂ)) * star W := by
    have := hA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  have habs : CFC.abs A = W * diagonal (fun i => ((|l i| : ℝ) : ℂ)) * star W := by
    rw [CFC.abs_eq_cfc_norm A hA, hA.cfc_eq, conj]; rfl
  have trc : ∀ a b : n → ℂ, ((W * diagonal a * star W) * (W * diagonal b * star W)).trace
      = ∑ i, a i * b i := by
    intro a b
    rw [show W * diagonal a * star W * (W * diagonal b * star W)
        = W * (diagonal a * (star W * W) * diagonal b) * star W by simp only [Matrix.mul_assoc],
      hWW, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul,
      diagonal_mul_diagonal, trace_diagonal]
  have trc1 : ∀ a : n → ℂ, (W * diagonal a * star W).trace = ∑ i, a i := by
    intro a
    rw [trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul, trace_diagonal]
  have psd : ∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) →
      (W * diagonal (fun i => ((f (l i) : ℝ) : ℂ)) * star W).PosSemidef := by
    intro f hf
    rw [star_eq_conjTranspose]
    refine PosSemidef.mul_mul_conjTranspose_same ?_ W
    refine PosSemidef.diagonal fun i => ?_
    change (0 : ℂ) ≤ _
    exact_mod_cast hf (l i)
  let q : ℝ → ℝ := fun x => if 0 ≤ x then 1 else 0
  refine ⟨W * diagonal (fun i => ((q (l i) : ℝ) : ℂ)) * star W,
    psd q (fun x => by simp only [q]; split_ifs <;> norm_num), ?_, ?_, ?_⟩
  · have : 1 - W * diagonal (fun i => ((q (l i) : ℝ) : ℂ)) * star W
        = W * diagonal (fun i => (((fun x => 1 - q x) (l i) : ℝ) : ℂ)) * star W := by
      rw [show (1 : Matrix n n ℂ) = W * diagonal (fun _ => (1 : ℂ)) * star W by
          rw [diagonal_one, Matrix.mul_one, hWW'], ← Matrix.sub_mul, ← Matrix.mul_sub,
        diagonal_sub]
      congr 3; funext i; push_cast; rfl
    rw [this]
    exact psd (fun x => 1 - q x) (fun x => by simp only [q]; split_ifs <;> norm_num)
  · rw [show W * diagonal (fun i => ((q (l i) : ℝ) : ℂ)) * star W *
        (W * diagonal (fun i => ((q (l i) : ℝ) : ℂ)) * star W)
        = W * (diagonal (fun i => ((q (l i) : ℝ) : ℂ)) * (star W * W) *
          diagonal (fun i => ((q (l i) : ℝ) : ℂ))) * star W by simp only [Matrix.mul_assoc],
      hWW, Matrix.mul_one, diagonal_mul_diagonal]
    have hq : (fun i => ((q (l i) : ℝ) : ℂ) * ((q (l i) : ℝ) : ℂ))
        = fun i => ((q (l i) : ℝ) : ℂ) := by
      funext i; by_cases h : 0 ≤ l i <;> simp [q, h]
    rw [hq]
  · have e1 : (traceNorm A : ℂ) = ∑ i, ((|l i| : ℝ) : ℂ) := by rw [← trace_abs, habs, trc1]
    have e2 := trc (fun i => ((q (l i) : ℝ) : ℂ)) (fun i => ((l i : ℝ) : ℂ))
    rw [← hAc] at e2
    have e3 := trc1 (fun i => ((l i : ℝ) : ℂ))
    rw [← hAc] at e3
    have e1' : traceNorm A = ∑ i, |l i| := by exact_mod_cast e1
    rw [e2, e3, e1', Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [q, ← Complex.ofReal_mul, Complex.ofReal_re]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring

/-- **POVM distinguishability**: for Hermitian `ρ`, `σ` and a POVM `E`,
`∑ₐ |Re Tr(Eₐ ρ) - Re Tr(Eₐ σ)| ≤ ‖ρ - σ‖₁`. -/
theorem sum_abs_povm_sub_le_traceNorm {A : Type*} [Fintype A] (E : POVM A n)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ∑ a, |(E.E a * ρ).trace.re - (E.E a * σ).trace.re| ≤ traceNorm (ρ - σ) := by
  classical
  set t : A → ℝ := fun a => (E.E a * (ρ - σ)).trace.re
  have ht : ∀ a, (E.E a * ρ).trace.re - (E.E a * σ).trace.re = t a := by
    intro a; simp [t, Matrix.mul_sub, trace_sub]
  simp only [ht]
  set S := Finset.univ.filter fun a => 0 ≤ t a
  set Q := ∑ a ∈ S, E.E a
  have hQ : Q.PosSemidef := posSemidef_sum _ fun a _ => E.posSemidef a
  have hQ1 : (1 - Q).PosSemidef := by
    have : 1 - Q = ∑ a ∈ Finset.univ.filter (fun a => ¬ 0 ≤ t a), E.E a := by
      rw [← E.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => 0 ≤ t a)]
      simp [Q, S]
    rw [this]; exact posSemidef_sum _ fun a _ => E.posSemidef a
  refine le_trans (le_of_eq ?_) (two_trace_mul_sub_le_traceNorm (hρ.sub hσ) hQ hQ1)
  have htr : (ρ - σ).trace.re = ∑ a, t a := by
    simp only [t, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, E.sum_eq_one, Matrix.one_mul]
  have hQt : (Q * (ρ - σ)).trace.re = ∑ a ∈ S, t a := by
    simp only [Q, t, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
  rw [htr, hQt, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => 0 ≤ t a),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => 0 ≤ t a) (fun a => t a)]
  rw [Finset.sum_congr rfl (fun a ha => abs_of_nonneg (Finset.mem_filter.1 ha).2),
    Finset.sum_congr rfl (fun a ha => abs_of_neg (not_le.1 (Finset.mem_filter.1 ha).2))]
  simp only [Finset.sum_neg_distrib, S]
  ring

end MIPStar.QInfo

end

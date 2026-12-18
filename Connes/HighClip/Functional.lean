module

public import Connes.HighClip.Saturate

@[expose] public section
/-! Truncated inversion at height 15/16. This is the bounded
functional-calculus comparison of LiftCut at a higher cutoff. -/
namespace MIPStar.Connes.HighClip

open Matrix ThomGame.Analysis Crown Terminal
open Move (Small)
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

def ratio (t : ℝ) := if 15/16 ≤ t then (16/15*t)⁻¹ else 0

theorem ratio_bound (t : ℝ) : ‖ratio t‖ ≤ 1 := by
  unfold ratio
  split_ifs with ht
  · have h : 1 ≤ 16/15*t := by linarith only [ht]
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
    exact inv_le_one_of_one_le₀ h
  norm_num

theorem product (t : ℝ) :
    (16/15:ℝ)*(ratio t*t) = spectralStep (15/16) t := by
  unfold ratio spectralStep
  split_ifs with ht
  · have h : 0 < 16/15*t := by linarith only [ht]
    rw [mul_left_comm,inv_mul_cancel₀ h.ne']
  ring

theorem complement {A : CMatrix n} (h₀ : 0 ≤ A) (h₁ : A ≤ 1) :
    1 - matrixUpperSpectralProjection A (15/16) ≤ (16:ℝ) • (1-A) := by
  have ha := h₀.isSelfAdjoint
  have h : ∀ t ∈ spectrum ℝ A, t ≤ 1 :=
    (cfc_le_one_iff (fun t : ℝ => t) A continuous_id.continuousOn ha).mp
      ((cfc_id' ℝ A ha).trans_le h₁)
  have c (f : ℝ → ℝ) : 1 - cfc f A = cfc (fun t : ℝ => 1-f t) A := by
    rw [cfc_sub _ _ A continuous_const.continuousOn (A.finite_real_spectrum.continuousOn _),
      cfc_const_one ℝ A ha]
  have h' : 1 - A = cfc (fun t : ℝ => 1-t) A :=
    by simpa only [cfc_id' ℝ A ha] using c (fun t : ℝ => t)
  rw [matrixUpperSpectralProjection,c,h',←cfc_const_mul _ _ _ (A.finite_real_spectrum.continuousOn _)]
  apply (cfc_le_iff _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _) ha).mpr
  intro t ht
  unfold spectralStep
  split_ifs with hu <;> linarith only [hu,h t ht]

theorem functional (D : StarSubalgebra ℂ (CMatrix n)) {A : CMatrix n}
    (ha : A ∈ D) (h₀ : 0 ≤ A) (h₁ : A ≤ 1) :
    ∃ P ∈ D, IsStarProjection P ∧ 1-P ≤ (16:ℝ) • (1-A) ∧
      ∃ B ∈ D, matrixOpNorm B ≤ 1 ∧ (16/15:ℝ) • (B*A) = P ∧ (16/15:ℝ) • (A*B) = P := by
  let f (g : ℝ → ℝ) := A.finite_real_spectrum.continuousOn g
  have sa := h₀.isSelfAdjoint
  refine ⟨matrixUpperSpectralProjection A (15/16),Block.functional_mem D ha sa _,
    matrixUpperSpectralProjection_projection _ _,complement h₀ h₁,
    cfc ratio A,Block.functional_mem D ha sa _,?_,?_,?_⟩
  · letI : CStarAlgebra (CMatrix n) := {}
    apply norm_cfc_le zero_le_one
    intro t _
    exact ratio_bound t
  · conv_lhs => arg 2; rhs; rw [←cfc_id' ℝ A sa]
    rw [←cfc_mul _ _ A (f _) (f _),←cfc_const_mul _ _ A (f _)]
    exact cfc_congr (fun t _ => product t)
  conv_lhs => arg 2; lhs; rw [←cfc_id' ℝ A sa]
  rw [←cfc_mul _ _ A (f _) (f _),←cfc_const_mul _ _ A (f _)]
  exact cfc_congr (fun t _ => by rw [mul_comm t,product])

end
end MIPStar.Connes.HighClip

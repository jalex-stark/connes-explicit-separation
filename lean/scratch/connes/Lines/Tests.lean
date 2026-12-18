import scratch.connes.Lines.Powers
import scratch.connes.AltPort.MatrixMixedNorm
import scratch.connes.AltPort.MatrixConditionalExpectation

/-! FINITE2.md §6. Translate mixed norm approximation back into the two
regularity tests, first with the denominator equal to the stacked dimension. -/
namespace MIPStar.Connes.Lines

open AltPort Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)}

omit [NeZero h] in
theorem unit_bound {F : CMatrix m →ₗ[ℂ] CMatrix m}
    (hf : matrixMixedNorm (F - matrixTraceProjection D) ≤ (1/2)^118)
    {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    hsNorm (F X - matrixTraceProjection D X) ≤ (1/2)^118 :=
  (hsNorm_apply_le_matrixMixedNorm (F - matrixTraceProjection D) X).trans
    ((mul_le_of_le_one_right (matrixMixedNorm_nonneg _) hx).trans hf)

/-- Contractions are tested after the smoother of (16). -/
theorem distance (hs : Twins.NormalSmooth W)
    (hf : matrixMixedNorm (heat W total - matrixTraceProjection D) ≤ (1/2)^118)
    (X : CMatrix m) (hx : matrixOpNorm X ≤ 1) :
    ∃ Z ∈ D, matrixOpNorm Z ≤ 1 ∧
      hsNorm (X-Z) ≤ 1024 * Real.sqrt (matrixCoordinateEnergy W X) + (1/2)^117 := by
  obtain ⟨Y,hy,hq,he⟩ := hs X hx
  refine ⟨matrixTraceProjection D Y,matrixTraceProjection_mem D _,
    (matrixTraceProjection_matrixOpNorm_le D _).trans hy,?_⟩
  have hu := unit_bound hf hy
  have ht := finiteUCP_matrixPower_displacement W total Y
  rw [total_cast] at ht
  rw [← err_eq] at hq he
  unfold err at hq he
  apply (triangle X Y _).trans
  apply (add_le_add hq ((triangle Y (heat W total Y) _).trans (add_le_add ht hu))).trans
  linarith only [he]

/-- Keeping the actual form on the right of the geometric estimate is
essential here. It supplies a second small factor in the energy bound. -/
theorem energy (hf : matrixMixedNorm (heat W total - matrixTraceProjection D) ≤ (1/2)^118)
    (X : CMatrix m) (hd : X ∈ D) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixCoordinateEnergy W X) ≤ (1/2)^117 := by
  have hu := unit_bound hf hx
  rw [matrixTraceProjection_eq_self D X hd,hsNorm_sub_comm] at hu
  have hn := (hsNorm_le_matrixOpNorm X).trans hx
  have ht := ((form_bounds W total X).1.trans (dot_cs _ _)).trans
    ((mul_le_of_le_one_left (hsNorm_nonneg _) hn).trans hu)
  rw [total_cast] at ht
  have hb := matrixIntertwiningEnergy_perturb_le m W W X (heat W total X)
  rw [matrixIntertwiningEnergy_eq_coordinate,matrixIntertwiningEnergy_eq_coordinate,
    rectHSNorm_eq_hsNorm] at hb
  have hl := pow_le_pow_left₀ (hsNorm_nonneg _) hu 2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [ht,hb,hl]⟩

#print axioms distance
#print axioms energy

end
end MIPStar.Connes.Lines

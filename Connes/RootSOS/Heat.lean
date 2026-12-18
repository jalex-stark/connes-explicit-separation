module

public import Connes.RootSOS.HeatBridge
public import Connes.RootSOS.HeatEstimate

@[expose] public section
/-! FINITE2 §2. The finite heat-map estimates as the two-input ALT interface,
including the specialization to six approximate shear unitaries. -/

namespace MIPStar.Connes.RootSOS

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ}

/-- The actual rational weak gap for the six-shear lazy average. -/
theorem shear_weak_gap_sharp (U : Fin 6 → UnitaryMatrix d) {ε : ℝ}
    (he : 0 ≤ ε) (h : UnsignedLaws U ε) :
    FiniteMatrixWeakGap U (269/24000) ((27857137/9000000) * ε) :=
  shear_estimate U he h

/-- FINITE2 §2 with a convenient factor of four in the error. -/
theorem shear_weak_gap (U : Fin 6 → UnitaryMatrix d) {ε : ℝ}
    (he : 0 ≤ ε) (h : UnsignedLaws U ε) :
    FiniteMatrixWeakGap U (269/24000) (4 * ε) := by
  intro X hX
  exact (shear_estimate U he h X hX).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) he))

variable [NeZero d] [NeZero h]

/-- Tunable finite defect control. Only the desired root energy bound and
the cumulative step tolerance are required besides the weak gap. -/
theorem heat_control_of_energy (U : Fin h → UnitaryMatrix d) {lam ε s : ℝ}
    (hlam : 1/512 ≤ lam) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε) (n : ℕ) (hd : n * Real.sqrt ε ≤ s)
    (hb : ∀ X, matrixOpNorm X ≤ 1 →
      Real.sqrt (matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X)) ≤ s) :
    FiniteUCPDefectControl U (matrixMarkovPowerCP U n).toLinearMap (1/2116) s := by
  have hroot : (Real.sqrt (1/2116 : ℝ))⁻¹ = 46 := by
    rw [show (1/2116 : ℝ) = (1/46)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [matrixMarkovPowerCP_toLinearMap]
  refine ⟨le_trans (by positivity) hd, ?_, hb⟩
  intro X hX
  rw [hroot]
  exact (heat_distance_sharp U hlam hε hgap n X hX).trans (add_le_add le_rfl hd)

/-- The logarithmic iteration length and sharp defect-control parameter. -/
theorem heat_control_sharp (U : Fin h → UnitaryMatrix d) {lam ε β : ℝ}
    (hlam : 1/512 ≤ lam) (hlam1 : lam ≤ 1) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε)
    (hβ : 0 < β) (hsmall : β ≤ (2^100 : ℝ)⁻¹) (htiny : ε ≤ β^16) :
    FiniteUCPDefectControl U (matrixMarkovPowerCP U (heatSteps β)).toLinearMap
      (1/2116) (heatError β) :=
  heat_control_of_energy U hlam hε hgap _ (heatSteps_distance hβ hsmall htiny)
    (fun X hX => (heat_uniform_sharp U hlam hlam1 hε hgap hβ hsmall htiny X hX).2)

/-- Dyadic version of finite defect control, for coefficient 64. -/
theorem heat_control (U : Fin h → UnitaryMatrix d) {lam ε β : ℝ}
    (hlam : 1/512 ≤ lam) (hlam1 : lam ≤ 1) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε)
    (hβ : 0 < β) (hsmall : β ≤ (2^100 : ℝ)⁻¹) (htiny : ε ≤ β^16) :
    FiniteUCPDefectControl U (matrixMarkovPowerCP U (heatSteps β)).toLinearMap
      (1/4096) (heatError β) := by
  have hroot : (Real.sqrt (1/4096 : ℝ))⁻¹ = 64 := by
    rw [show (1/4096 : ℝ) = (1/64)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have t := heat_uniform U hlam hlam1 hε hgap hβ hsmall htiny
  rw [matrixMarkovPowerCP_toLinearMap]
  refine ⟨sq_nonneg _, ?_, fun X hX => (t X hX).2⟩
  intro X hX
  rw [hroot]
  exact (t X hX).1

omit [NeZero h] in
/-- An end-to-end bounded heat map on a six-shear tuple. -/
theorem shear_heat (U : Fin 6 → UnitaryMatrix d) {ε β : ℝ}
    (he : 0 ≤ ε) (hu : UnsignedLaws U ε)
    (hβ : 0 < β) (hsmall : β ≤ (2^100 : ℝ)⁻¹) (htiny : 4*ε ≤ β^16) :
    FiniteUCPDefectControl U (matrixMarkovPowerCP U (heatSteps β)).toLinearMap
      (1/2116) (heatError β) :=
  heat_control_sharp U (by norm_num) (by norm_num) (by positivity)
    (shear_weak_gap U he hu) hβ hsmall htiny

#print axioms shear_weak_gap
#print axioms shear_weak_gap_sharp
#print axioms heat_control_of_energy
#print axioms heat_control_sharp
#print axioms heat_control
#print axioms shear_heat

end MIPStar.Connes.RootSOS

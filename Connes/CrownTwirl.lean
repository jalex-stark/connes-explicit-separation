module

public import Connes.CrownWeak
public import Connes.CrownPropagate
public import Connes.CrownShears

@[expose] public section
/-! FINITE2 §2. The three-term rotation average as a trace-preserving
completely positive map. Use the inverse rather than the square to make the
map exactly self-adjoint before using the approximate order law. -/

namespace MIPStar.Connes.Crown

open ThomGame.Analysis ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ}

/-- The average over the three rotation positions. -/
def rotateMap (r : UnitaryMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d :=
  ((1/3 : ℝ) : ℂ) • (LinearMap.id + act r + act r⁻¹)

theorem rotate_eq (r : UnitaryMatrix d) (X : CMatrix d) :
    rotateMap r X = (1/3 : ℝ) • (X + act r X + act r⁻¹ X) := by
  simp only [rotateMap, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    Complex.coe_smul]

/-- Positivity at every amplification. -/
def rotateCP (r : UnitaryMatrix d) : CMatrix d →CP CMatrix d where
  toLinearMap := rotateMap r
  map_cstarMatrix_nonneg' := by
    intro k M hM
    have e : M.map (rotateMap r) = ((1/3 : ℝ) : ℂ) •
        (M + M.map (act r) + M.map (act r⁻¹)) := by
      apply CStarMatrix.ext
      intro i j
      simp only [rotateMap, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        CStarMatrix.map_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply]
    rw [e]
    apply smul_nonneg (by exact_mod_cast (show (0 : ℝ) ≤ 1/3 by norm_num))
    exact add_nonneg (add_nonneg hM (matrixUnitaryConjugation_amplification_nonneg r k M hM))
      (matrixUnitaryConjugation_amplification_nonneg r⁻¹ k M hM)

theorem rotate_trace (r : UnitaryMatrix d) (X : CMatrix d) :
    normalizedTrace (rotateMap r X) = normalizedTrace X := by
  simp only [rotateMap, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    normalizedTrace_smul, normalizedTrace_add, act, matrixUnitaryConjugation_trace]
  push_cast
  ring

theorem rotate_op (r : UnitaryMatrix d) {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    matrixOpNorm (rotateMap r X) ≤ 1 := by
  rw [rotate_eq, ← Complex.coe_smul, matrixOpNorm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  linarith only [matrixOpNorm_add_le (X+act r X) (act r⁻¹ X),matrixOpNorm_add_le X (act r X),
    act_op r X,act_op r⁻¹ X,hx]

#print axioms rotateCP

end
end MIPStar.Connes.Crown

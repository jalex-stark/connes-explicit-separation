module

public import Connes.ResetCorner
public import Connes.GyzInterface
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section
/-! RESET §4. Embed a self-adjoint test A as the real part of
a unitary close in squared norm to the scalar i. -/
namespace MIPStar.Connes.Reset

open Matrix Finset ThomGame.Analysis
open scoped MatrixIndexCompat
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {m : ℕ} {A X E : CMatrix m}

theorem cap (a : IsSelfAdjoint A) (h : ‖A‖ ≤ 1) : 0 ≤ 1-A^2 := by
  rw [sub_nonneg,sq]
  have u := matrixContraction_gram_le_support 1 A (IsStarProjection.one _) (Matrix.mul_one _) h
  rwa [a.star_eq] at u

theorem root_dist (a : IsSelfAdjoint A) (h : ‖A‖ ≤ 1) :
    hsNorm (CFC.sqrt ((1:CMatrix m)-A^2) - 1)^2 ≤ hsNorm A^2 := by
  let B := CFC.sqrt ((1:CMatrix m)-A^2)
  have b : Bᴴ = B := (CFC.sqrt_nonneg _).isSelfAdjoint.isHermitian.eq
  have g : Bᴴ * B = 1-A^2 := by
    rw [b]
    exact CFC.sqrt_mul_sqrt_self _ (cap a h)
  have u : Bᴴ * B ≤ 1 := by
    rw [g,sq]
    apply sub_le_self
    simpa only [a.star_eq] using star_mul_self_nonneg A
  have v := matrixRectAbs_ge_gram_of_gram_le_one u
  rw [matrixRectAbs,g] at v
  have t := matrixTraceReal_mono m v
  rw [matrixTraceReal_sub] at t
  change matrixTraceReal m (1:CMatrix m) - matrixTraceReal m (A^2) ≤ matrixTraceReal m B at t
  change rectHSNorm m (B-1)^2 ≤ rectHSNorm m A^2
  rw [rectHSNorm_sub_sq,g,conjTranspose_one,Matrix.one_mul,b,Matrix.mul_one,
    matrixTraceReal_sub,← matrixTraceReal_gram m A,a.isHermitian.eq,← sq]
  linarith only [t]

def spin (A : selfAdjoint (CMatrix m)) (h : ‖A‖ ≤ 1) : UnitaryMatrix m :=
  selfAdjoint.unitarySelfAddISMul A h

variable (A₀ : selfAdjoint (CMatrix m)) (h : ‖A₀‖ ≤ 1)

theorem spin_comm (g : Commute E (A₀ : CMatrix m)) : Commute E (spin A₀ h).val := by
  change Commute E ((A₀ : CMatrix m) + Complex.I • CFC.sqrt (1-(A₀ : CMatrix m)^2))
  apply g.add_right
  apply Commute.smul_right
  rw [matrixSqrt_eq_real_cfc (cap A₀.property h)]
  exact ((Commute.one_right E).sub_right (g.pow_right 2)).symm.cfc_real _ |>.symm

theorem spin_dist [NeZero m] :
    hsNorm ((spin A₀ h).val - Complex.I • (1:CMatrix m))^2 ≤ 2 * hsNorm A₀.val^2 := by
  change hsNorm ((A₀.val + Complex.I • CFC.sqrt (1-A₀.val^2)) - Complex.I • (1:CMatrix m))^2 ≤ _
  rw [add_sub_assoc,← smul_sub,hsNorm_selfAdjoint_add_I_smul_sq A₀.property
    ((CFC.sqrt_nonneg _).isSelfAdjoint.sub (IsStarProjection.one _).isSelfAdjoint)]
  linarith only [root_dist A₀.property h]

theorem spin_lower (X : CMatrix m) :
    hsNorm (br A₀.val X) ≤ hsNorm (br (spin A₀ h).val X) := by
  let U := spin A₀ h
  have f : U.val + star U.val = (2:ℂ) • A₀.val := by
    have t : star U.val = A₀.val - Complex.I • CFC.sqrt (1-A₀.val^2) :=
      selfAdjoint.star_coe_unitarySelfAddISMul A₀ h
    have v : U.val = A₀.val + Complex.I • CFC.sqrt (1-A₀.val^2) := rfl
    rw [t,v,two_smul]
    abel
  have l : br U.val X + br (star U.val) X = (2:ℂ) • br A₀.val X := by
    rw [show br U.val X + br (star U.val) X = br (U.val+star U.val) X from by
      simp only [br,Matrix.add_mul,Matrix.mul_add]; abel,f]
    simp only [br,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  have t := hsNorm_add_le (br U.val X) (br (star U.val) X)
  have r : hsNorm (br (star U.val) X) = hsNorm (br U.val X) :=
    hsNorm_unitary_star_commutator _ _
  rw [l,hsNorm_smul,Complex.norm_ofNat,r] at t
  change _ ≤ hsNorm (br U.val X)
  linarith only [t]

#print axioms spin_comm
#print axioms spin_dist
#print axioms spin_lower
end
end MIPStar.Connes.Reset

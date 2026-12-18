module

public import Connes.GyzInterface

/-!
# Isometric transport into a reducing corner

We specialize MatrixKit's frame API to normalized traces and energies. The
statements serve the role of MatrixReducingFrame and MatrixScalarCornerMass
in the Gao–Yu–Zhi formalization.
-/

@[expose] public section
namespace MIPStar.Connes.MatrixSupport

open AltPort Matrix Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d n h : ℕ} {P : CMatrix d} {F : Matrix (Fin d) (Fin n) ℂ}

theorem matrixFrameLift_support (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = P) (Y : CMatrix n) :
    P * matrixFrameLift F Y = matrixFrameLift F Y ∧
      matrixFrameLift F Y * P = matrixFrameLift F Y := by
  rw [← hFf, ← matrixFrameLift_one, matrixFrameLift_mul hFi, matrixFrameLift_mul hFi,
    one_mul, mul_one]
  exact ⟨rfl, rfl⟩

/-- A reducing unitary acts as an actual unitary on the coordinates of the frame. -/
theorem exists_matrixFrameReducingUnitary (hP : IsStarProjection P)
    (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = P) (U : UnitaryMatrix d) (hred : Commute P U.val) :
    ∃ V : UnitaryMatrix n, matrixFrameLift F V.val = P * U.val := by
  let B := Fᴴ * U.val * F
  have intertwines : F * B = U.val * F := by
    unfold B
    have fixed : P * F = F := by rw [← hFf, Matrix.mul_assoc, hFi, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFf, hred.eq, Matrix.mul_assoc, fixed]
  have gram : Bᴴ * B = 1 := by
    have e := congrArg (fun X => Xᴴ * X) intertwines
    have hu : U.valᴴ * U.val = 1 := U.prop.1
    simp only [conjTranspose_mul, Matrix.mul_assoc] at e
    rwa [← Matrix.mul_assoc Fᴴ F, hFi, Matrix.one_mul, ← Matrix.mul_assoc U.valᴴ U.val,
      hu, Matrix.one_mul, hFi] at e
  refine ⟨⟨B, mem_unitaryGroup_iff'.mpr gram⟩, ?_⟩
  change matrixFrameLift F (Fᴴ * U.val * F) = _
  rw [matrixFrameLift_compression, hFf, hred.eq, Matrix.mul_assoc,
    hP.isIdempotentElem.eq]

variable [NeZero n]

theorem hsNorm_frameLift_sq (hFi : Fᴴ * F = 1) (Y : CMatrix n) :
    hsNorm (matrixFrameLift F Y) ^ 2 = (n : ℝ) / d * hsNorm Y ^ 2 := by
  rw [← rectHSNorm_eq_hsNorm, matrixFrameLift_hsNorm d hFi, rectHSNorm_sq, hsNorm_sq,
    div_mul_eq_mul_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem normalizedTrace_frameLift_scale (hFi : Fᴴ * F = 1) (Y : CMatrix n) :
    normalizedTrace (matrixFrameLift F Y) = (n : ℂ) / d * normalizedTrace Y := by
  have e : (matrixFrameLift F Y).trace = Y.trace := by
    rw [matrixFrameLift, trace_mul_comm, ← Matrix.mul_assoc, hFi, Matrix.one_mul]
  rw [normalizedTrace, e, normalizedTrace, div_mul_eq_mul_div,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Restrict all commutators to the same corner before summing their energies. -/
theorem matrixCoordinateEnergy_frameLift (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = P)
    (U : Fin h → UnitaryMatrix d) (V : Fin h → UnitaryMatrix n)
    (hred : ∀ j, Commute P (U j).val) (hV : ∀ j, matrixFrameLift F (V j).val = P * (U j).val)
    (Y : CMatrix n) : matrixCoordinateEnergy U (matrixFrameLift F Y) =
      (n : ℝ) / d * matrixCoordinateEnergy V Y := by
  obtain ⟨hl, hr⟩ := matrixFrameLift_support hFi hFf Y
  unfold matrixCoordinateEnergy
  rw [mul_left_comm ((n : ℝ) / d), Finset.mul_sum _ _ ((n : ℝ) / d)]
  refine congrArg (lazyMarkovWeight h * ·) (sum_congr rfl fun j _ => ?_)
  rw [← hsNorm_frameLift_sq hFi, matrixFrameLift_sub, ← matrixFrameLift_mul hFi,
    ← matrixFrameLift_mul hFi, hV, ← mul_assoc (matrixFrameLift F Y) P, hr,
    (hred j).eq, mul_assoc (U j).val, hl]

omit [NeZero n] in
theorem matrixCorner_scalar_norm_sq [NeZero d] (hP : IsStarProjection P) (hne : P ≠ 0)
    (X : CMatrix d) :
    hsNorm ((normalizedTrace X / normalizedTrace P) • P) ^ 2 =
      ‖normalizedTrace X‖ ^ 2 / (normalizedTrace P).re := by
  have hp := matrixProjection_trace_re_pos hP hne
  have np : ‖normalizedTrace P‖ = (normalizedTrace P).re := by
    conv_lhs => rw [← normalizedTrace_selfAdjoint_real hP.isSelfAdjoint]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  rw [hsNorm_smul, mul_pow, norm_div, div_pow, hsNorm_projection_sq hP, np]
  field_simp

end MIPStar.Connes.MatrixSupport

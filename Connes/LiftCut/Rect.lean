module

public import Connes.OneMatch.Pool
public import Connes.OneMatch.Prices
public import Connes.Bands.Interface
public import Connes.TerminalWindow
public import Connes.Refine.Recover
public import Connes.GyzInterface
public import Connes.Padding.Fixed
public import Connes.Rim.Transfer
public import Connes.SixRepair.Rate
public import Connes.Layered.Exclusion
public import Connes.Layered.Dilute
public import Connes.Pulse.Family
public import Connes.Pulse.Rounding
public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.Survey.Marker
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.Refine.Mass
public import Connes.Gauge.Bills
public import Connes.HalfStack.Stage
public import Connes.Vary.Levels
public import Connes.Radius.Transport
public import Connes.Radius.Bills
public import Connes.Quota.Combine
public import Connes.HalfStack.Dimension
public import Connes.HalfStack.Interface
public import Connes.Ramp.Round
public import Connes.Climb.Parameters
public import Connes.Radius.Coverage
public import Connes.Ramp.Stage
public import Connes.Pulse.Pair
public import Connes.Spare.Recovered
public import Connes.Direct.Move
public import Connes.Spare.Perturb
public import Connes.Direct.Regular

@[expose] public section
/-!
# Rectangular norm and energy estimates

The denominator is arbitrary. This allows an isometric inclusion
followed by the separate padding of the input dimension.
-/
namespace MIPStar.Connes.LiftCut

open Matrix ThomGame.Analysis Crown Terminal
open Move (Small)
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

theorem scale (r : ℕ) (a : ℝ) (X : Matrix (Fin m) (Fin d) ℂ) :
    rectHSNorm r (a • X) = |a| * rectHSNorm r X := by
  rw [←Complex.coe_smul,rectHSNorm_smul,Complex.norm_real,Real.norm_eq_abs]

theorem scale_energy (r : ℕ) (U : Fin h → UnitaryMatrix d) (W : Fin h → UnitaryMatrix m)
    (a : ℝ) (X : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r U W (a • X) = a^2 * matrixIntertwiningEnergy r U W X := by
  simp only [matrixIntertwiningEnergy, Matrix.mul_smul,Matrix.smul_mul,←smul_sub,scale,mul_pow,
    sq_abs,←Finset.mul_sum,mul_left_comm (lazyMarkovWeight h) (a^2)]

theorem triangle (r : ℕ) (X Y Z : Matrix (Fin m) (Fin d) ℂ) :
    rectHSNorm r (X-Z) ≤ rectHSNorm r (X-Y) + rectHSNorm r (Y-Z) := by
  simpa only [sub_add_sub_cancel] using rectHSNorm_add_le r (X-Y) (Y-Z)

theorem shift [NeZero h] (r : ℕ) (U : Fin h → UnitaryMatrix d) (W : Fin h → UnitaryMatrix m)
    (X Y : Matrix (Fin m) (Fin d) ℂ) :
    Real.sqrt (matrixIntertwiningEnergy r U W X) ≤
      Real.sqrt (matrixIntertwiningEnergy r U W Y) + rectHSNorm r (X-Y) := by
  have h₀ := Real.sqrt_le_iff.mpr
    ⟨rectHSNorm_nonneg _ _,matrixIntertwiningEnergy_le_hsNorm_sq r U W (X-Y)⟩
  refine le_trans ?_ (add_le_add le_rfl h₀)
  unfold matrixIntertwiningEnergy
  apply Twins.weighted_triangle _ _ _ (fun _ => rectHSNorm_nonneg _ _)
  intro j
  have he : (W j).val * X - X * (U j).val =
      ((W j).val * Y - Y * (U j).val) +
      ((W j).val * (X-Y) - (X-Y) * (U j).val) := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  exact rectHSNorm_add_le r _ _

/-- Pair against a projection of trace at most one, even when the
ambient identity has larger trace. -/
theorem pair (r : ℕ) {P X : CMatrix m} (hp : IsStarProjection P)
    (ht : matrixTraceReal r P ≤ 1) {u : ℝ} (hu : 0 < u) (hx : rectHSNorm r X ≤ u) :
    matrixTraceReal r (P*X) ≤ u := by
  have h := sq_nonneg (rectHSNorm r (u • P-X))
  rw [rectHSNorm_sub_sq,conjTranspose_smul,star_trivial,hp.isSelfAdjoint.isHermitian.eq,
    smul_mul_assoc,mul_smul_comm,hp.isIdempotentElem.eq,smul_mul_assoc,matrixTraceReal_real_smul,
    matrixTraceReal_real_smul,matrixTraceReal_real_smul,matrixTraceReal_gram] at h
  apply (mul_le_mul_iff_right₀ hu).mp
  linarith only [h,pow_le_pow_left₀ (rectHSNorm_nonneg _ _) hx 2,
    mul_le_mul_of_nonneg_left ht (sq_nonneg u)]

end
end MIPStar.Connes.LiftCut

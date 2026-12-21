import Deprecated.Connes.Phase3Obstruction.SundialFinish

/-! Reuse the final transfer of HaloTest at threshold one fifth.
There is no reserve left to protect at this stage. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Weighted Hinge Heat Accel FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 650000
set_option maxRecDepth 13000
variable {d : ℕ} {X Y : CMatrix d} {e s : ℝ}

theorem domination (hp : 0 ≤ X) (hs : 1/5 ≤ s) : matrixSpectralCut X s ≤ (25:ℝ) • X^2 := by
  have h (t : ℝ) (_ : t ∈ spectrum ℝ X) : spectralStep s t ≤ 25*(t*t) := by
    unfold spectralStep
    split_ifs with h
    · nlinarith only [hs.trans h]
    · nlinarith only [sq_nonneg t]
  have z := cfc_mono (a:=X) h (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)
  rw [cfc_const_mul _ _ X (X.finite_real_spectrum.continuousOn _),
    cfc_mul (fun x : ℝ => x) (fun x => x) X (X.finite_real_spectrum.continuousOn _)
      (X.finite_real_spectrum.continuousOn _), cfc_id' ℝ X hp.isSelfAdjoint] at z
  rwa [pow_two]

theorem transfer {x y : UnitaryMatrix d} (hp : 0 ≤ X) (hs : 1/5 ≤ s)
    (h : WeightedNear X e x y) : WeightedNear (matrixSpectralCut X s) (5*e) x y := by
  have a := h.pos
  have p := matrixSpectralCut_isStarProjection hp.isSelfAdjoint.isHermitian s
  have z := price_mono x y (domination hp hs)
  rw [map_smul,smul_eq_mul,price_sq x y hp.isSelfAdjoint] at z
  apply le_of_sq_le_sq _ (by positivity)
  exact (sq_le_price x y p.nonneg (sub_nonneg.mp p.one_sub_nonneg)).trans
    (z.trans (by linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) h 2]))

#print axioms transfer
end MIPStar.Connes.Phase3Obstruction.Sundial

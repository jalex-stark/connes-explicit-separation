import Connes.Phase3Obstruction.PrismShade
import Connes.Phase3Obstruction.LensFinish

/-!
A direct threshold estimate lets us change the matrix before
the last cut. This step has no future reserve to pay. Restrict
the threshold to the interval [1/10,9/10].
-/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open AltPort Crown Weighted Hinge Heat Accel FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 650000
set_option maxRecDepth 13000
variable {d : ℕ} {X Y : CMatrix d} {e s : ℝ}

theorem domination (hp : 0 ≤ X) (hs : 1/10 ≤ s) : matrixSpectralCut X s ≤ (100:ℝ) • X^2 := by
  have h (t : ℝ) (_ : t ∈ spectrum ℝ X) : spectralStep s t ≤ 100*(t*t) := by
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

theorem transfer {x y : UnitaryMatrix d} (hp : 0 ≤ X) (hs : 1/10 ≤ s)
    (h : WeightedNear X e x y) : WeightedNear (matrixSpectralCut X s) (10*e) x y := by
  have a := h.pos
  have p := matrixSpectralCut_isStarProjection hp.isSelfAdjoint.isHermitian s
  have z := price_mono x y (domination hp hs)
  rw [map_smul,smul_eq_mul,price_sq x y hp.isSelfAdjoint] at z
  apply le_of_sq_le_sq _ (by positivity)
  exact (sq_le_price x y p.nonneg (sub_nonneg.mp p.one_sub_nonneg)).trans
    (z.trans (by linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) h 2]))

theorem hsNorm_sub_le (X Y : CMatrix d) : hsNorm (X-Y) ≤ hsNorm X + hsNorm Y := by
  have h := triangle X 0 Y
  rwa [hsNorm_sub_comm 0,sub_zero,sub_zero] at h

theorem replace {x y : UnitaryMatrix d} (h : WeightedNear X e x y) :
    WeightedNear Y (e+2*hsNorm (X-Y)) x y := by
  have g := hsNorm_sub_le (x.val*(X-Y)) (y.val*(X-Y))
  rw [hsNorm_unitary_mul,hsNorm_unitary_mul,← sub_mul] at g
  have k := hsNorm_sub_le ((x.val-y.val)*X) ((x.val-y.val)*(X-Y))
  rw [← mul_sub,sub_sub_cancel] at k
  exact k.trans (add_le_add h (g.trans_eq (two_mul _).symm))

#print axioms transfer
#print axioms replace
end MIPStar.Connes.Phase3Obstruction.Halo

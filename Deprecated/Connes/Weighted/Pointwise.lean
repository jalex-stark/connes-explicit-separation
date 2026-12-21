import Connes.Weighted.Pointwise
import Deprecated.Connes.Weighted.Endpoints
import Deprecated.Connes.Weighted.HeatPath

/-! Declarations formerly in `Connes.Weighted.Pointwise` that no main theorem uses. -/

/-! A pointwise weak gap for the six shears. The only relation tests
needed at X compare the two endpoint unitaries of each stored walk
after right multiplication by X. -/

namespace MIPStar.Connes.Weighted

open AltPort RootSOS ShearSharp Crown FiveSharp
open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {X : CMatrix d} {e : ℝ}

theorem shear_mixed (U : Fin 6 → UnitaryMatrix d)
    (hx : IsSelfAdjoint X) (he : 0 ≤ e)
    (h : ∀ p, WeightedNear X e (endpoints U p).1 (endpoints U p).2) :
    269/24000 * matrixCoordinateEnergy U X ≤
      hsNorm (X - matrixLazyMarkov U X)^2 + 43 * e * Real.sqrt (matrixCoordinateEnergy U X) := by
  let R := 20 * Real.sqrt (matrixCoordinateEnergy U X)
  have hr : 0 ≤ R := by unfold R; positivity
  have ht := endpoint_gap U pair_pos (RootSOS.ad X) (ad_kernel X)
    (clip X R) (show 0 ≤ 2 * R * e by positivity) (fun p => clip_at hx (h p) hr) (clip_short U X)
  have eq (Y : CMatrix d) : q ((24 : ℝ) • Y) = 576 * q Y := by
    simp only [q, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, tr_smul]
    ring
  have hE : (∑ j, q (bracket (U j).val X)) = 24 * matrixCoordinateEnergy U X := by
    simp only [port_energy, ConnesALT.energy, Nat.cast_ofNat]
    ring
  rw [movement_ad, lap_ad, pair_q, eq, hE] at ht
  dsimp only [R] at ht
  rw [port_markov, port_hs_sq]
  linarith only [ht, mul_nonneg he (Real.sqrt_nonneg (matrixCoordinateEnergy U X))]

theorem shear_pointwise (U : Fin 6 → UnitaryMatrix d)
    (hx : IsSelfAdjoint X) (he : 0 ≤ e)
    (h : ∀ p, WeightedNear X e (endpoints U p).1 (endpoints U p).2) :
    AtGap U X ((512 * e)^2) := by
  have ht := shear_mixed U hx he h
  have hE := matrixCoordinateEnergy_nonneg U X
  have hy := sq_nonneg (Real.sqrt (matrixCoordinateEnergy U X) / 16 - 512 * e)
  rw [sub_sq, div_pow, Real.sq_sqrt hE] at hy
  unfold AtGap
  linarith only [ht, hy, hE, mul_nonneg he (Real.sqrt_nonneg (matrixCoordinateEnergy U X))]

#print axioms shear_pointwise

end MIPStar.Connes.Weighted

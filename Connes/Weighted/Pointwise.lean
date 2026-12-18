module

public import Connes.Weighted.Endpoints
public import Connes.Weighted.Price
public import Connes.Weighted.HeatPath
public import Connes.FiveSharp.WeightedNear
public import Connes.ShearSharp.Clip

@[expose] public section
/-! A pointwise weak gap for the six shears. The only relation tests
needed at X compare the two endpoint unitaries of each stored walk
after right multiplication by X. -/

namespace MIPStar.Connes.Weighted

open ThomGame.Analysis RootSOS ShearSharp Crown FiveSharp
open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {X : CMatrix d} {e : ℝ}

theorem step_eq (X : CMatrix d) (x : UnitaryMatrix d) :
    step X x = hsNorm (X - act x X) := by
  change Real.sqrt (q (X - act x X)) = _
  rw [← Crown.hs_sq, Real.sqrt_sq (hsNorm_nonneg _)]

theorem clip_at {x y : UnitaryMatrix d} (hx : IsSelfAdjoint X)
    (h : WeightedNear X e x y) {R : ℝ} (hR : 0 ≤ R) :
    |clip X R x - clip X R y| ≤ 2 * R * e := by
  have t : |step X x - step X y| ≤ 2 * e := by
    rw [step_eq, step_eq]
    have ht := (weighted_conjugate x y hx).trans
      (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    have hl := triangle X (act x X) (act y X)
    have hr := triangle X (act y X) (act x X)
    rw [hsNorm_sub_comm (act y X) (act x X)] at hr
    exact abs_le.mpr ⟨by linarith only [ht, hl], by linarith only [ht, hr]⟩
  rw [clip, clip, sub_sub_sub_cancel_left, abs_sub_comm]
  exact (clip_bound hR (step_nonneg _ _) (step_nonneg _ _)).trans
    ((mul_le_mul_of_nonneg_left t hR).trans_eq (by ring))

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

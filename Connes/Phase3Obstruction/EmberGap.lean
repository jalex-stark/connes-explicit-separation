import Connes.Phase3Obstruction.EmberNorm

/-! Specialize the transport estimate to the true endpoint costs
before applying the scalar argument of ShearSharp.Final. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open Ray (Entries)
open RootSOS Microstate ConnesRound ConnesALT AltPort Matrix ShearSharp
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

theorem orbit (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : Entries U (uCost d) δ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    269/1000 * (∑ j, q (bracket (U j).val X)) ≤
      q ((24 : ℝ) • (X - markov U X)) +
        369216 * (Real.sqrt (matrixCoordinateEnergy U X) * δ) := by
  have t := orbit_bound U pair_pos (ad X) (ad_kernel X)
  rw [movement_ad,lap_ad,pair_q] at t
  have c := (collect U X (Ray.signedPrices U (uCost d) h) hX rowsChecked).trans
    (mul_le_mul_of_nonneg_right (lengthBound U X) he)
  unfold score at c
  linarith only [t,c]

theorem mix (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : Entries U (uCost d) δ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    269/24000 * matrixCoordinateEnergy U X ≤
      hsNorm (X - matrixLazyMarkov U X)^2 + 641 * δ * Real.sqrt (matrixCoordinateEnergy U X) := by
  have ht := orbit U he h X hX
  have e (Y : CMatrix d) : q ((24 : ℝ) • Y) = 576 * q Y := by
    simp only [q, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, tr_smul]
    ring
  have hE : (∑ j, q (bracket (U j).val X)) = 24 * matrixCoordinateEnergy U X := by
    simp only [port_energy, energy, Nat.cast_ofNat]
    ring
  rw [e, hE] at ht
  rw [port_markov, port_hs_sq]
  linarith only [ht, mul_nonneg he (Real.sqrt_nonneg (matrixCoordinateEnergy U X))]

theorem gap (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : Entries U (uCost d) δ) (lam ρ c : ℝ)
    (hl : lam + ρ^2 ≤ 269/24000) (hc : 641/2 ≤ ρ * c) :
    FiniteMatrixWeakGap U lam ((c * δ)^2) := by
  intro X hX
  have ht := mix U he h X hX
  have hE := matrixCoordinateEnergy_nonneg U X
  have hy := sq_nonneg (ρ * Real.sqrt (matrixCoordinateEnergy U X) - c * δ)
  rw [sub_sq, mul_pow, Real.sq_sqrt hE] at hy
  have ha := mul_le_mul_of_nonneg_right hl hE
  have hb := mul_le_mul_of_nonneg_right hc
    (mul_nonneg he (Real.sqrt_nonneg (matrixCoordinateEnergy U X)))
  linarith only [ht, hy, ha, hb]

#print axioms gap
end MIPStar.Connes.Phase3Obstruction.Ember

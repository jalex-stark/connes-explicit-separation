import Deprecated.Connes.Phase3Obstruction.ScaleTransport
import Deprecated.Connes.ShearSharp.Final

/-! Specialize the orbit estimate to the clipped short-word extension
of ShearSharp.Clip, then use the scalar argument of ShearSharp.Final. -/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open RootSOS Microstate ConnesRound ConnesALT AltPort Matrix ShearSharp
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

theorem orbit (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (h : Entries U (uCost d) δ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    269/1000 * (∑ j, q (bracket (U j).val X)) ≤
      q ((24 : ℝ) • (X - markov U X)) +
        (7881146144/2000000) * (2 * (20 * Real.sqrt (matrixCoordinateEnergy U X)) * δ) := by
  let R := 20 * Real.sqrt (matrixCoordinateEnergy U X)
  have hR : 0 ≤ R := by unfold R; positivity
  have ht := extensionBound U (uCost d) h pair_pos (ad X) (ad_kernel X)
    (clip X R) (show 0 ≤ 2 * R by positivity) (clip_lip X hX hR) (clip_short U X)
  rw [movement_ad, lap_ad, pair_q] at ht
  exact ht

theorem mix (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : Entries U (uCost d) δ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    269/24000 * matrixCoordinateEnergy U X ≤
      hsNorm (X - matrixLazyMarkov U X)^2 + 274 * δ * Real.sqrt (matrixCoordinateEnergy U X) := by
  have ht := orbit U h X hX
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
    (hl : lam + ρ^2 ≤ 269/24000) (hc : 137 ≤ ρ * c) :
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
end MIPStar.Connes.Phase3Obstruction.Scale

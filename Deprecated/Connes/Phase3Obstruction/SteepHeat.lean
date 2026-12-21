import Deprecated.Connes.Phase3Obstruction.SteepGain

/-! The nine-step induction with different lamp and shear budgets. -/
namespace MIPStar.Connes.Phase3Obstruction.Steep
open Variance (Bridges baseBridges sixBridges orbit)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem finish (g : Control B δ (r+14))
    (u₁ : Bound B.powers (tiny (r+14+1))) (p : Bridges B δ) (hd₁ : 4096*δ ≤ tiny (r+14+1)) (hn : n = 2^14) (hr : r ≤ 64)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (Crown.chain (B.channel n) 9 X)) ≤ tiny r := by
  let q := tiny (r+14)
  have hp : 0 ≤ q := (tiny_pos _).le
  let P (j u : ℕ) := Real.sqrt (cost B.G (Crown.chain (B.channel n) j X)) ≤ u*q
  have step {j u : ℕ} (h : P j u) (v : ℕ) (hv : 13200*u + 2^25 ≤ v^2) : P (j+1) v := by
    have hm : 13200*(u:ℝ)+2^25 ≤ (v:ℝ)^2 := by exact_mod_cast hv
    have h₀ := gain g u₁ p hd₁ (by omega) hn _ ((g.active hn).contracts j _ hx)
    unfold P at h ⊢
    rw [chain_last]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,h₀.trans ?_⟩
    change 13200*Real.sqrt (cost B.G (Crown.chain (B.channel n) j X))*q + 2^25*q^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right h hp,mul_le_mul_of_nonneg_right hm (sq_nonneg q)]
  have h0 : P 0 (2^81) := by
    change Real.sqrt (cost B.G X) ≤ _
    rw [cost_egy]
    apply (matrixCoordinateEnergy_sqrt_le_hsNorm B.G X).trans
    apply ((hsNorm_le_matrixOpNorm X).trans hx).trans
    have le : tiny 81 ≤ q := tiny_anti (by omega)
    push_cast
    linarith only [le, show tiny 81 = 1 / 2^81 by norm_num [tiny]]
  have h1 := step h0 178649493807921 (by decide)
  have h2 := step h1 1535634501 (by decide)
  have h3 := step h2 4502268 (by decide)
  have h4 := step h3 243852 (by decide)
  have h5 := step h4 57030 (by decide)
  have h6 := step h5 28042 (by decide)
  have h7 := step h6 20093 (by decide)
  have h8 := step h7 17286 (by decide)
  have h9 := step h8 (2^14) (by decide)
  unfold P q at h9
  push_cast at h9
  exact h9.trans_eq (by simpa only [show (2:ℝ)^14 = 16384 by norm_num] using tiny_shift r 14)

theorem paired (g : Control B δ (r+14))
    (u₁ : Bound B.powers (tiny (r+14+1))) (p : Bridges B δ) (hd₁ : 4096*δ ≤ tiny (r+14+1)) (hn : n = 2^14) (hr : r ≤ 64) :
    Paired B.G (tiny r) := by
  have a := g.active hn
  refine ⟨Crown.chain (B.channel n) 9,a.unit _,a.preserves _,⟨(tiny_pos _).le,?_,?_⟩,
    ninePairing (Heat.Bound.six_pair B hn.le)⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    change hsNorm (X - Crown.chain (B.channel n) 9 X) ≤ 256 * Real.sqrt (cost B.G X) + tiny r
    have b := compactDistance g hn X hx 9
    rw [Nat.cast_ofNat] at b
    have hp := tiny_pos r
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    rw [← tiny_shift r 14]
    linarith only [b,Real.sq_sqrt (cost_pos B.G X), cost_pos B.G X, sq_nonneg (tiny (r+14)),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos (r+14)).le]
  · intro X hx
    rw [← cost_egy]
    exact finish g u₁ p hd₁ hn hr X hx

theorem five (g : Control B δ (r+14)) (hn : n = 2^14) : Paired B.H (tiny r) := by
  have hc := SixGap.powers_le B
  refine ⟨matrixMarkovPowerCP B.powers n,matrixLazyMarkov_pow_one _ _,
    matrixLazyMarkov_pow_trace _ _,⟨(tiny_pos _).le,?_,?_⟩,Heat.Bound.first_pair (by omega) hc⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    have a := hc X
    rw [cost_sum] at a
    norm_num at a
    have p : Real.sqrt (cost B.powers X) ≤ 12*Real.sqrt (cost B.H X) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by
        linarith only [a,cost_pos B.H X,Real.sq_sqrt (cost_pos B.H X)]⟩
    have u := (dist _ _ _).trans (Heat.short hn g.u (tiny_pos _).le X hx)
    exact u.trans (add_le_add
      (by linarith only [p,Real.sqrt_nonneg (cost B.H X)]) (by rw [show (2048:ℝ) = 2^11 by norm_num]; exact tiny_mul (by omega)))
  · intro X hx
    rw [← cost_egy]
    have l := g.a.after (root hn g.u g.lim hx)
    rw [total_eq] at l
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+14) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+14))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

theorem both (g : Control B δ (r+14))
    (u₁ : Bound B.powers (tiny (r+14+1))) (p : Bridges B δ) (hd₁ : 4096*δ ≤ tiny (r+14+1)) (hr : r ≤ 64) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) :=
  ⟨five g rfl,paired g u₁ p hd₁ rfl hr⟩

open Accel (Global)

#print axioms both
end MIPStar.Connes.Phase3Obstruction.Steep

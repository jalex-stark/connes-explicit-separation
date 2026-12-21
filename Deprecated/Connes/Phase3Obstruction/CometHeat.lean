import Deprecated.Connes.Phase3Obstruction.CometGain

/-! Run one initial estimate, then eight estimates that use the
small lamp energy from the preceding cycle. -/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1220000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem finish (g : Control B δ (r+12))
    (v₁ : Scale.Shift B.shears (tiny (r+12))) (u₁ : Bound B.powers (tiny (r+12+1))) (p : Bridges B δ) (hd₁ : 2048*δ ≤ tiny (r+12+1)) (hn : n = 2^14) (hr : r ≤ 63)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (Crown.chain (B.channel n) 9 X)) ≤ tiny r := by
  let q := tiny (r+12)
  have hp : 0 ≤ q := (tiny_pos _).le
  let P (j u : ℕ) := Real.sqrt (cost B.G (Crown.chain (B.channel n) j X)) ≤ u*q
  let c (j : ℕ) : ℕ := if j = 0 then 65 else 48
  have step {j u : ℕ} (h : P j u) (v : ℕ) (hv : 74*c j*u + 220000 ≤ v^2) : P (j+1) v := by
    have hm : 74*(c j:ℝ)*(u:ℝ)+220000 ≤ (v:ℝ)^2 := by exact_mod_cast hv
    have hj := (g.active hn).contracts j _ hx
    have hs := gain g v₁ u₁ p hd₁ (by omega) hn _ hj (c j)
    have h₀ := hs (by
      cases j with
      | zero =>
        change length B.powers n (B.half n X) ≤ (↑(65:ℕ) : ℝ)*Real.sqrt (cost B.G X) + 2200*q
        simpa only [Nat.cast_ofNat] using Scale.reach g v₁ u₁ hn X hx
      | succ k =>
        have ha : cost B.powers (Crown.chain (B.channel n) (k+1) X) ≤ 43 * tiny (r+12+1)^2 := by
          rw [chain_last,Six.channel_eq]
          exact Steep.heatSquared (by omega) u₁ (by omega)
            (rotate_op _ (heat_op _ _ ((g.active hn).contracts k _ hx)))
        simp only [c,Nat.succ_ne_zero,if_false,Nat.cast_ofNat]
        exact Scale.warm g v₁ u₁ hn _ hj ha)
    unfold P at h ⊢
    rw [chain_last]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,h₀.trans ?_⟩
    change 74*(c j:ℝ)*Real.sqrt (cost B.G (Crown.chain (B.channel n) j X))*q + 220000*q^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hp) (Nat.cast_nonneg (α:=ℝ) (c j)),
      mul_le_mul_of_nonneg_right hm (sq_nonneg q)]
  have h0 : P 0 (2^81) := by
    change Real.sqrt (cost B.G X) ≤ _
    rw [cost_egy]
    apply (matrixCoordinateEnergy_sqrt_le_hsNorm B.G X).trans
    apply ((hsNorm_le_matrixOpNorm X).trans hx).trans
    have le : tiny 81 ≤ q := tiny_anti (by omega)
    push_cast
    linarith only [le, show tiny 81 = 1 / 2^81 by norm_num [tiny]]
  have h1 := step h0 107841858221624 (by unfold c; decide)
  have h2 := step h1 618913791 (by unfold c; decide)
  have h3 := step h2 1482695 (by unfold c; decide)
  have h4 := step h3 72573 (by unfold c; decide)
  have h5 := step h4 16063 (by unfold c; decide)
  have h6 := step h5 7569 (by unfold c; decide)
  have h7 := step h6 5207 (by unfold c; decide)
  have h8 := step h7 4327 (by unfold c; decide)
  have h9 := step h8 (2^12) (by unfold c; decide)
  unfold P q at h9
  push_cast at h9
  exact h9.trans_eq (by simpa only [show (2:ℝ)^12 = 4096 by norm_num] using tiny_shift r 12)

theorem paired (g : Control B δ (r+12))
    (v₁ : Scale.Shift B.shears (tiny (r+12))) (u₁ : Bound B.powers (tiny (r+12+1))) (p : Bridges B δ) (hd₁ : 2048*δ ≤ tiny (r+12+1)) (hn : n = 2^14) (hr : r ≤ 63) :
    Paired B.G (tiny r) := by
  have a := g.active hn
  refine ⟨Crown.chain (B.channel n) 9,a.unit _,a.preserves _,⟨(tiny_pos _).le,?_,?_⟩,
    ninePairing (Heat.Bound.six_pair B hn.le)⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    change hsNorm (X - Crown.chain (B.channel n) 9 X) ≤ 256 * Real.sqrt (cost B.G X) + tiny r
    have b := distance g v₁ u₁ hn X hx 9
    rw [Nat.cast_ofNat] at b
    have hp := tiny_pos r
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    rw [← tiny_shift r 12]
    linarith only [b,Real.sq_sqrt (cost_pos B.G X), cost_pos B.G X, sq_nonneg (tiny (r+12)),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos (r+12)).le]
  · intro X hx
    rw [← cost_egy]
    exact finish g v₁ u₁ p hd₁ hn hr X hx

theorem five (g : Control B δ (r+12)) (hn : n = 2^14) : Paired B.H (tiny r) := by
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
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+12) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+12))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

#print axioms paired
end MIPStar.Connes.Phase3Obstruction.Comet

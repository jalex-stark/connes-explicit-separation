import Connes.Phase3Obstruction.EmberEarly

/-! Run one initial estimate, then eight estimates that use the
small lamp energy from the preceding cycle. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound)

open Ray (Regular)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 660000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}


open Flint (Shift contract unitChain traceChain relax)
theorem sweep (g : Control B (9/2*δ) (r+11))
    (v₁ : Shift B.shears (3/5*tiny (r+11))) (u₁ : Bound B.powers ((5/16*tiny (r+11)))) (gv : Regular B δ) (hd₁ : 640*δ ≤ (5/16*tiny (r+11))) (hn : n = 5600) (hr : r ≤ 63)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (Crown.chain (B.channel n) 9 X)) ≤ tiny r := by
  let q := tiny (r+11)
  have hp : 0 ≤ q := (tiny_pos _).le
  let P (j u : ℕ) := Real.sqrt (cost B.G (Crown.chain (B.channel n) j X)) ≤ u*q
  let c (j : ℕ) : ℕ := if j = 0 then 70 else 37
  have step {j u : ℕ} (h : P j u) (v : ℕ) (hv : 45*c j*u + 55000 ≤ v^2) : P (j+1) v := by
    have hm : 45*(c j:ℝ)*(u:ℝ)+55000 ≤ (v:ℝ)^2 := by exact_mod_cast hv
    have hj := contract B n j _ hx
    have hs := gain g v₁ u₁ gv hd₁ (by omega) hn _ hj (c j)
    have h₀ := hs (by
      cases j with
      | zero =>
        change length B.powers n (B.half n X) ≤ (↑(70:ℕ) : ℝ)*Real.sqrt (cost B.G X) + 900*q
        simpa only [Nat.cast_ofNat] using reach g v₁ u₁ hn X hx
      | succ k =>
        have ha : cost B.powers (Crown.chain (B.channel n) (k+1) X) ≤ 43 * (5/16*tiny (r+11))^2 := by
          rw [chain_last,Six.channel_eq]
          exact settled (by omega) u₁ (by omega)
            (rotate_op _ (heat_op _ _ (contract B n k _ hx)))
        simp only [c,Nat.succ_ne_zero,if_false,Nat.cast_ofNat]
        exact warm gv (by linarith only [hd₁]) v₁ u₁ hn _ hj ha)
    unfold P at h ⊢
    rw [chain_last]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,h₀.trans ?_⟩
    change 45*(c j:ℝ)*Real.sqrt (cost B.G (Crown.chain (B.channel n) j X))*q + 55000*q^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hp) (Nat.cast_nonneg (α:=ℝ) (c j)),
      mul_le_mul_of_nonneg_right hm (sq_nonneg q)]
  have h0 : P 0 (2^74) := by
    change Real.sqrt (cost B.G X) ≤ _
    rw [cost_egy]
    apply (matrixCoordinateEnergy_sqrt_le_hsNorm B.G X).trans
    apply ((hsNorm_le_matrixOpNorm X).trans hx).trans
    have le : tiny 74 ≤ q := tiny_anti (by omega)
    push_cast
    linarith only [le, show tiny 74 = 1 / 2^74 by norm_num [tiny]]
  have h1 := step h0 7713742132335 (by unfold c; decide)
  have h2 := step h1 113328641 (by unfold c; decide)
  have h3 := step h2 434388 (by unfold c; decide)
  have h4 := step h3 26895 (by unfold c; decide)
  have h5 := step h4 6696 (by unfold c; decide)
  have h6 := step h5 3348 (by unfold c; decide)
  have h7 := step h6 2373 (by unfold c; decide)
  have h8 := step h7 2002 (by unfold c; decide)
  have h9 := step h8 (2^11) (by unfold c; decide)
  unfold P q at h9
  push_cast at h9
  exact h9.trans_eq (by simpa only [show (2:ℝ)^11 = 2048 by norm_num] using tiny_shift r 11)

theorem paired (g : Control B (9/2*δ) (r+11))
    (v₁ : Shift B.shears (3/5*tiny (r+11))) (u₁ : Bound B.powers ((5/16*tiny (r+11)))) (gv : Regular B δ) (hd₁ : 640*δ ≤ (5/16*tiny (r+11))) (hn : n = 5600) (hr : r ≤ 63) :
    Paired B.G (tiny r) := by
  refine ⟨Crown.chain (B.channel n) 9,unitChain B n 9,traceChain B n 9,⟨(tiny_pos _).le,?_,?_⟩,
    ninePairing (Heat.Bound.six_pair B (by omega))⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    change hsNorm (X - Crown.chain (B.channel n) 9 X) ≤ 256 * Real.sqrt (cost B.G X) + tiny r
    have b := distance g v₁ u₁ hn X hx 9
    rw [Nat.cast_ofNat] at b
    have hp := tiny_pos r
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    rw [← tiny_shift r 11]
    linarith only [b,Real.sq_sqrt (cost_pos B.G X), cost_pos B.G X, sq_nonneg (tiny (r+11)),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos (r+11)).le]
  · intro X hx
    rw [← cost_egy]
    exact sweep g v₁ u₁ gv hd₁ hn hr X hx

theorem twinBoth (g : Control B (9/2*δ) (r+11)) (v₁ : Shift B.shears (3/5*tiny (r+11)))
    (u₁ : Bound B.powers ((5/16*tiny (r+11)))) (gv : Regular B δ) (hd₁ : 640*δ ≤ (5/16*tiny (r+11))) (hr : r ≤ 63) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) :=
  by
  have e := earlyFive hr g u₁ rfl
  exact ⟨e,paired g v₁ u₁ gv hd₁ rfl hr,relax e⟩

#print axioms twinBoth
end MIPStar.Connes.Phase3Obstruction.Ember

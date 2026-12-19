import Connes.Phase3Obstruction.FlintDistance

/-! Run one initial estimate, then eight estimates that use the
small lamp energy from the preceding cycle. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound)
open Comet (settled)
open Ray (Regular)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 150000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem unitChain (B : Six d) (n j : ℕ) : Crown.chain (B.channel n) j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [chain_last,ih,B.channel_one]

theorem traceChain (B : Six d) (n j : ℕ) (X : CMatrix d) :
    normalizedTrace (Crown.chain (B.channel n) j X) = normalizedTrace X := by
  induction j with
  | zero => rfl
  | succ j ih => rw [chain_last,B.channel_trace,ih]

omit [NeZero d] in
theorem contract (B : Six d) (n j : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    matrixOpNorm (Crown.chain (B.channel n) j X) ≤ 1 := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [chain_last,Six.channel_eq]
    exact heat_op _ _ (rotate_op _ (heat_op _ _ ih))

omit [NeZero d] in
theorem relax (h : Paired B.H (tiny (r+5))) : Paired B.H (tiny r) := by
  obtain ⟨F,h1,ht,⟨_,a,b⟩,p⟩ := h
  have w : tiny (r+5) ≤ tiny r := tiny_anti (by omega)
  exact ⟨F,h1,ht,⟨(tiny_pos _).le,fun X hx => (a X hx).trans (add_le_add le_rfl w),
    fun X hx => (b X hx).trans w⟩,p⟩

theorem earlyFive (hr : r ≤ 63) (g : Control B δ (r+11)) (u₁ : Bound B.powers (tiny (r+11+2))) (hn : n = 2280) : Paired B.H (tiny (r+5)) := by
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
    have a := Steep.capAt (n:=1140) u₁ X hx 570 (by decide)
    rw [Nat.cast_ofNat] at a
    have l := Comet.short B.powers 1140 X
    rw [show 1140+1140=n from hn.symm] at l
    have e : hsNorm (X - heat B.powers n X) ≤ 15*Real.sqrt (cost B.powers X) + 256*tiny (r+11+2) := by
      have ht := (tiny_pos (r+11+2)).le
      apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
      linarith only [a,l,Real.sq_sqrt (cost_pos B.powers X),cost_pos B.powers X,
        sq_nonneg (tiny (r+11+2)),mul_nonneg (Real.sqrt_nonneg (cost B.powers X)) ht]
    have u := e
    exact u.trans (add_le_add
      (by linarith only [p,Real.sqrt_nonneg (cost B.H X)]) (by rw [show (256:ℝ) = 2^8 by norm_num]; exact tiny_mul (by omega)))
  · intro X hx
    rw [← cost_egy]
    have m := settled hn.ge u₁ (by omega) hx
    have t : Real.sqrt (cost B.powers (heat B.powers n X)) ≤ 15*tiny (r+11+2) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by linarith only [m,sq_nonneg (tiny (r+11+2))]⟩
    have l := g.a.after t
    rw [total_eq] at l
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+11+2) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+11+2))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

theorem sweep (g : Control B (9/2*δ) (r+11))
    (v₁ : Shift B.shears (4/5*tiny (r+11))) (u₁ : Bound B.powers (tiny (r+11+2))) (gv : Regular B δ) (hd₁ : 1024*δ ≤ tiny (r+11+2)) (hn : n = 5600) (hr : r ≤ 63)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (Crown.chain (B.channel n) 9 X)) ≤ tiny r := by
  let q := tiny (r+11)
  have hp : 0 ≤ q := (tiny_pos _).le
  let P (j u : ℕ) := Real.sqrt (cost B.G (Crown.chain (B.channel n) j X)) ≤ u*q
  let c (j : ℕ) : ℕ := if j = 0 then 70 else 50
  have step {j u : ℕ} (h : P j u) (v : ℕ) (hv : 37*c j*u + 50000 ≤ v^2) : P (j+1) v := by
    have hm : 37*(c j:ℝ)*(u:ℝ)+50000 ≤ (v:ℝ)^2 := by exact_mod_cast hv
    have hj := contract B n j _ hx
    have hs := gain g v₁ u₁ gv hd₁ (by omega) hn _ hj (c j)
    have h₀ := hs (by
      cases j with
      | zero =>
        change length B.powers n (B.half n X) ≤ (↑(70:ℕ) : ℝ)*Real.sqrt (cost B.G X) + 900*q
        simpa only [Nat.cast_ofNat] using reach g v₁ u₁ hn X hx
      | succ k =>
        have ha : cost B.powers (Crown.chain (B.channel n) (k+1) X) ≤ 43 * tiny (r+11+2)^2 := by
          rw [chain_last,Six.channel_eq]
          exact Steep.heatSquared (by omega) u₁ (by omega)
            (rotate_op _ (heat_op _ _ (contract B n k _ hx)))
        simp only [c,Nat.succ_ne_zero,if_false,Nat.cast_ofNat]
        exact warm g v₁ u₁ hn _ hj ha)
    unfold P at h ⊢
    rw [chain_last]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,h₀.trans ?_⟩
    change 37*(c j:ℝ)*Real.sqrt (cost B.G (Crown.chain (B.channel n) j X))*q + 50000*q^2 ≤ _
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
  have h1 := step h0 6994549074997 (by unfold c; decide)
  have h2 := step h1 113753751 (by unfold c; decide)
  have h3 := step h2 458743 (by unfold c; decide)
  have h4 := step h3 29133 (by unfold c; decide)
  have h5 := step h4 7345 (by unfold c; decide)
  have h6 := step h5 3694 (by unfold c; decide)
  have h7 := step h6 2624 (by unfold c; decide)
  have h8 := step h7 2215 (by unfold c; decide)
  have h9 := step h8 (2^11) (by unfold c; decide)
  unfold P q at h9
  push_cast at h9
  exact h9.trans_eq (by simpa only [show (2:ℝ)^11 = 2048 by norm_num] using tiny_shift r 11)

theorem paired (g : Control B (9/2*δ) (r+11))
    (v₁ : Shift B.shears (4/5*tiny (r+11))) (u₁ : Bound B.powers (tiny (r+11+2))) (gv : Regular B δ) (hd₁ : 1024*δ ≤ tiny (r+11+2)) (hn : n = 5600) (hr : r ≤ 63) :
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

theorem twinBoth (g : Control B (9/2*δ) (r+11)) (v₁ : Shift B.shears (4/5*tiny (r+11)))
    (u₁ : Bound B.powers (tiny (r+11+2))) (gv : Regular B δ) (hd₁ : 1024*δ ≤ tiny (r+11+2)) (hr : r ≤ 63) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) :=
  by
  have e := earlyFive hr g u₁ rfl
  exact ⟨e,paired g v₁ u₁ gv hd₁ rfl hr,relax e⟩

#print axioms twinBoth
end MIPStar.Connes.Phase3Obstruction.Flint

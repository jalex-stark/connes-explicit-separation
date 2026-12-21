import Deprecated.Connes.Phase3Obstruction.Distance

/-!
The six-step heat chain. The one-step energy uses HeatGain.lean
with slightly less rounding, and the final five-coordinate channel
uses the same construction as HeatTightChannels.lean.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem gainLimit (g : Control B δ s) (hn : n = 2^14) (Z : CMatrix d)
    (hz : matrixOpNorm Z ≤ 1) :
    cost B.G (B.channel n Z) ≤
      978000*Real.sqrt (cost B.G Z)*tiny s + 2^25*tiny s^2 := by
  let Y := B.channel n Z
  have a := g.a.after (g.lamp_energy hn Z hz)
  have u := sum_le_sum (s:=univ) (fun i _ => g.crossing hn Z hz i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at u
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  simp only [first,Nat.cast_ofNat] at t
  unfold totalFive at a
  dsimp only [Y] at t
  linarith only [t,a,u,sq_nonneg (tiny s),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) (tiny_pos s).le]

theorem sixEnd (g : Control B δ (r+21)) (hn : n = 2^14) (hr : r ≤ 64)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (Crown.chain (B.channel n) 6 X)) ≤ tiny r := by
  let q := tiny (r+21)
  have hp : 0 ≤ q := (tiny_pos _).le
  let P (j u : ℕ) := Real.sqrt (cost B.G (Crown.chain (B.channel n) j X)) ≤ u*q
  have step {j u : ℕ} (h : P j u) (v : ℕ) (hv : 978000*u + 2^25 ≤ v^2) : P (j+1) v := by
    have hm : 978000*(u:ℝ)+2^25 ≤ (v:ℝ)^2 := by exact_mod_cast hv
    have h₀ := gainLimit g hn _ ((g.active hn).contracts j _ hx)
    unfold P at h ⊢
    rw [chain_last]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,h₀.trans ?_⟩
    change 978000*Real.sqrt (cost B.G (Crown.chain (B.channel n) j X))*q + 2^25*q^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right h hp,mul_le_mul_of_nonneg_right hm (sq_nonneg q)]
  have h0 : P 0 (2^86) := by
    change Real.sqrt (cost B.G X) ≤ _
    rw [cost_egy]
    apply (matrixCoordinateEnergy_sqrt_le_hsNorm B.G X).trans
    apply ((hsNorm_le_matrixOpNorm X).trans hx).trans
    have le : tiny 86 ≤ q := tiny_anti (by omega)
    push_cast
    linarith only [le, show tiny 86 = 1 / 2^86 by norm_num [tiny]]
  have h1 := step h0 8698797899785859 (by decide)
  have h2 := step h1 92235699954 (by decide)
  have h3 := step h2 300343994 (by decide)
  have h4 := step h3 17138742 (by decide)
  have h5 := step h4 4094109 (by decide)
  have h6 := step h5 (2^21) (by decide)
  unfold P q at h6
  push_cast at h6
  exact h6.trans_eq (by simpa only [show (2:ℝ)^21 = 2097152 by norm_num] using tiny_shift r 21)

theorem sixPairing {G : Fin 9 → UnitaryMatrix d} {Φ : CMatrix d →CP CMatrix d}
    (a : Heat.Bound.PotBound G Φ) (X : CMatrix d) :
    (normalizedTrace (star X * (X - Crown.chain Φ 6 X))).re ≤
      2^26 * matrixCoordinateEnergy G X := by
  have k (j : ℕ) : pot X (Crown.chain Φ j X) ≤ j*(4*2^14*216*cost G X) := by
    induction j with
    | zero =>
      change pot X X ≤ _
      rw [pot_start,Nat.cast_zero,zero_mul]
    | succ j ih =>
      rw [chain_last,Nat.cast_succ,add_mul,one_mul]
      exact (a _ _).trans (add_le_add ih le_rfl)
  have hk := k 6
  rw [Nat.cast_ofNat] at hk
  rw [← cost_egy]
  apply Thermal.pairing
  linarith only [hk,cost_pos G X]

theorem pairedNine (g : Control B δ (r+21)) (hn : n = 2^14) (hr : r ≤ 64) :
    Paired B.G (tiny r) := by
  have a := g.active hn
  refine ⟨Crown.chain (B.channel n) 6,a.unit _,a.preserves _,⟨(tiny_pos _).le,?_,?_⟩,
    sixPairing (Heat.Bound.six_pair B hn.le)⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    change hsNorm (X - Crown.chain (B.channel n) 6 X) ≤ 256 * Real.sqrt (cost B.G X) + tiny r
    have b := distanceChain g hn X hx 6
    rw [Nat.cast_ofNat] at b
    have hp := tiny_pos r
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    rw [← tiny_shift r 21]
    linarith only [b,Real.sq_sqrt (cost_pos B.G X), cost_pos B.G X, sq_nonneg (tiny (r+21)),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos (r+21)).le]
  · intro X hx
    rw [← cost_egy]
    exact sixEnd g hn hr X hx

theorem pairedFive (g : Control B δ (r+21)) (hn : n = 2^14) : Paired B.H (tiny r) := by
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
    have u := (dist _ _ _).trans (short hn g.u (tiny_pos _).le X hx)
    exact u.trans (add_le_add
      (by linarith only [p,Real.sqrt_nonneg (cost B.H X)]) (by rw [show (2048:ℝ) = 2^11 by norm_num]; exact tiny_mul (by omega)))
  · intro X hx
    rw [← cost_egy]
    have l := g.a.after (root hn g.u g.lim hx)
    rw [total_eq] at l
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+21) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+21))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

theorem pairedBoth (g : Control B δ (r+21)) (hr : r ≤ 64) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) :=
  ⟨pairedFive g rfl,pairedNine g rfl hr⟩

#print axioms pairedBoth
end MIPStar.Connes.Phase3Obstruction

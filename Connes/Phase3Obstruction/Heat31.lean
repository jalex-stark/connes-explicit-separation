import Connes.Phase3Obstruction.NineGain
import Connes.Phase3Obstruction.Heat34

/-! The nine-step induction revisited with the quadrilateral estimate. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem nineEnd (g : Control B δ (r+18)) (hn : n = 2^14) (hr : r ≤ 64)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (Crown.chain (B.channel n) 9 X)) ≤ tiny r := by
  let q := tiny (r+18)
  have hp : 0 ≤ q := (tiny_pos _).le
  let P (j u : ℕ) := Real.sqrt (cost B.G (Crown.chain (B.channel n) j X)) ≤ u*q
  have step {j u : ℕ} (h : P j u) (v : ℕ) (hv : 236000*u + 2^25 ≤ v^2) : P (j+1) v := by
    have hm : 236000*(u:ℝ)+2^25 ≤ (v:ℝ)^2 := by exact_mod_cast hv
    have h₀ := nineGain g hn _ ((g.active hn).contracts j _ hx)
    unfold P at h ⊢
    rw [chain_last]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,h₀.trans ?_⟩
    change 236000*Real.sqrt (cost B.G (Crown.chain (B.channel n) j X))*q + 2^25*q^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right h hp,mul_le_mul_of_nonneg_right hm (sq_nonneg q)]
  have h0 : P 0 (2^82) := by
    change Real.sqrt (cost B.G X) ≤ _
    rw [cost_egy]
    apply (matrixCoordinateEnergy_sqrt_le_hsNorm B.G X).trans
    apply ((hsNorm_le_matrixOpNorm X).trans hx).trans
    have le : tiny 82 ≤ q := tiny_anti (by omega)
    push_cast
    linarith only [le, show tiny 82 = 1 / 2^82 by norm_num [tiny]]
  have h1 := step h0 1068281785727067 (by decide)
  have h2 := step h1 15878113913 (by decide)
  have h3 := step h2 61214663 (by decide)
  have h4 := step h3 3800881 (by decide)
  have h5 := step h4 947123 (by decide)
  have h6 := step h5 472816 (by decide)
  have h7 := step h6 334093 (by decide)
  have h8 := step h7 280855 (by decide)
  have h9 := step h8 (2^18) (by decide)
  unfold P q at h9
  push_cast at h9
  exact h9.trans_eq (by simpa only [show (2:ℝ)^18 = 262144 by norm_num] using tiny_shift r 18)

theorem ninePairing {G : Fin 9 → UnitaryMatrix d} {Φ : CMatrix d →CP CMatrix d}
    (a : Heat.Bound.PotBound G Φ) (X : CMatrix d) :
    (normalizedTrace (star X * (X - Crown.chain Φ 9 X))).re ≤
      2^26 * matrixCoordinateEnergy G X := by
  have k (j : ℕ) : pot X (Crown.chain Φ j X) ≤ j*(4*2^14*216*cost G X) := by
    induction j with
    | zero =>
      change pot X X ≤ _
      rw [pot_start,Nat.cast_zero,zero_mul]
    | succ j ih =>
      rw [chain_last,Nat.cast_succ,add_mul,one_mul]
      exact (a _ _).trans (add_le_add ih le_rfl)
  have hk := k 9
  rw [Nat.cast_ofNat] at hk
  rw [← cost_egy]
  apply Thermal.pairing
  linarith only [hk,cost_pos G X]

theorem ninePaired (g : Control B δ (r+18)) (hn : n = 2^14) (hr : r ≤ 64) :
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
    rw [← tiny_shift r 18]
    linarith only [b,Real.sq_sqrt (cost_pos B.G X), cost_pos B.G X, sq_nonneg (tiny (r+18)),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos (r+18)).le]
  · intro X hx
    rw [← cost_egy]
    exact nineEnd g hn hr X hx

theorem nineFive (g : Control B δ (r+18)) (hn : n = 2^14) : Paired B.H (tiny r) := by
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
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+18) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+18))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

theorem nineBoth (g : Control B δ (r+18)) (hr : r ≤ 64) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) :=
  ⟨nineFive g rfl,ninePaired g rfl hr⟩

open Accel (Global)

theorem base31 {B : Base d} (g : B.Inputs δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+31)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.pos
  have a : 2^13*δ ≤ tiny (r+18) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+18)) := by
    apply Global.of_weak (Skew.base_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := Skew.first g a
  have ctrl : Control (initial B) δ (r+18) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact nineBoth ctrl up

theorem six31 {B : Six d} (g : B.Strong δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+31)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^13*δ ≤ tiny (r+18) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+18)) := by
    apply Global.of_weak (Skew.six_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := Skew.other g a
  have ctrl : Control B δ (r+18) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact nineBoth ctrl up

theorem denial91 : Heat.Denial 91 := by
  intro d hd B h
  exact ATCutMassFit.smoothSix (δ:=tiny 91) (β:=tiny 60) (η:=tiny 15) (by
    intro n hn A a
    exact six31 a (by decide) le_rfl) (by norm_num [tiny]) le_rfl le_rfl h

theorem rigid95 : Rigidity (tiny 95) := by
  refine ATCutMassFit.smoothFour (δ:=tiny 95) (β:=tiny 64) ?_ (by norm_num [tiny]) le_rfl
    (tiny_anti (by decide))
  intro n hn A a
  exact base31 a (by decide) le_rfl

#print axioms denial91
#print axioms rigid95
end MIPStar.Connes.Phase3Obstruction

import Deprecated.Connes.Phase3Obstruction.Split

/-! The nine-step induction with different lamp and shear budgets. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem splitEnd (g : Control B δ (r+17))
    (u₁ : Accel.Global B.powers (tiny (r+17+1))) (hd₁ : 256*δ ≤ tiny (r+17+1)) (hn : n = 2^14) (hr : r ≤ 64)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (Crown.chain (B.channel n) 9 X)) ≤ tiny r := by
  let q := tiny (r+17)
  have hp : 0 ≤ q := (tiny_pos _).le
  let P (j u : ℕ) := Real.sqrt (cost B.G (Crown.chain (B.channel n) j X)) ≤ u*q
  have step {j u : ℕ} (h : P j u) (v : ℕ) (hv : 119500*u + 2^25 ≤ v^2) : P (j+1) v := by
    have hm : 119500*(u:ℝ)+2^25 ≤ (v:ℝ)^2 := by exact_mod_cast hv
    have h₀ := splitGain g u₁ hd₁ (by omega) hn _ ((g.active hn).contracts j _ hx)
    unfold P at h ⊢
    rw [chain_last]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,h₀.trans ?_⟩
    change 119500*Real.sqrt (cost B.G (Crown.chain (B.channel n) j X))*q + 2^25*q^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right h hp,mul_le_mul_of_nonneg_right hm (sq_nonneg q)]
  have h0 : P 0 (2^81) := by
    change Real.sqrt (cost B.G X) ≤ _
    rw [cost_egy]
    apply (matrixCoordinateEnergy_sqrt_le_hsNorm B.G X).trans
    apply ((hsNorm_le_matrixOpNorm X).trans hx).trans
    have le : tiny 81 ≤ q := tiny_anti (by omega)
    push_cast
    linarith only [le, show tiny 81 = 1 / 2^81 by norm_num [tiny]]
  have h1 := step h0 537525135121974 (by decide)
  have h2 := step h1 8014627481 (by decide)
  have h3 := step h2 30947505 (by decide)
  have h4 := step h3 1923087 (by decide)
  have h5 := step h4 479419 (by decide)
  have h6 := step h5 239425 (by decide)
  have h7 := step h6 169248 (by decide)
  have h8 := step h7 142334 (by decide)
  have h9 := step h8 (2^17) (by decide)
  unfold P q at h9
  push_cast at h9
  exact h9.trans_eq (by simpa only [show (2:ℝ)^17 = 131072 by norm_num] using tiny_shift r 17)

theorem splitPaired (g : Control B δ (r+17))
    (u₁ : Accel.Global B.powers (tiny (r+17+1))) (hd₁ : 256*δ ≤ tiny (r+17+1)) (hn : n = 2^14) (hr : r ≤ 64) :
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
    rw [← tiny_shift r 17]
    linarith only [b,Real.sq_sqrt (cost_pos B.G X), cost_pos B.G X, sq_nonneg (tiny (r+17)),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos (r+17)).le]
  · intro X hx
    rw [← cost_egy]
    exact splitEnd g u₁ hd₁ hn hr X hx

theorem splitFive (g : Control B δ (r+17)) (hn : n = 2^14) : Paired B.H (tiny r) := by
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
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+17) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+17))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

theorem splitBoth (g : Control B δ (r+17))
    (u₁ : Accel.Global B.powers (tiny (r+17+1))) (hd₁ : 256*δ ≤ tiny (r+17+1)) (hr : r ≤ 64) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) :=
  ⟨splitFive g rfl,splitPaired g u₁ hd₁ rfl hr⟩

open Accel (Global)

theorem base30 {B : Base d} (g : B.Inputs δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+30)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.pos
  have a : 2^13*δ ≤ tiny (r+17) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+17)) := by
    apply Global.of_weak (Skew.base_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have y : 2^12*δ ≤ tiny (r+17+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Global B.powers (tiny (r+17+1)) := by
    apply Global.of_weak (baseMeanWeak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) y 2,sq_nonneg δ]
  have v := Skew.first g a
  have ctrl : Control (initial B) δ (r+17) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact splitBoth ctrl u₁ (by linarith only [y,p]) up

theorem six30 {B : Six d} (g : B.Strong δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+30)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^13*δ ≤ tiny (r+17) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+17)) := by
    apply Global.of_weak (Skew.six_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have y : 2^12*δ ≤ tiny (r+17+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Global B.powers (tiny (r+17+1)) := by
    apply Global.of_weak (sixMeanWeak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) y 2,sq_nonneg δ]
  have v := Skew.other g a
  have ctrl : Control B δ (r+17) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact splitBoth ctrl u₁ (by linarith only [y,p]) up

theorem denial90 : Heat.Denial 90 := by
  intro d hd B h
  exact ATCutMassFit.smoothSix (δ:=tiny 90) (β:=tiny 60) (η:=tiny 15) (by
    intro n hn A a
    exact six30 a (by decide) le_rfl) (by norm_num [tiny]) le_rfl le_rfl h

theorem rigid94 : Rigidity (tiny 94) := by
  refine ATCutMassFit.smoothFour (δ:=tiny 94) (β:=tiny 64) ?_ (by norm_num [tiny]) le_rfl
    (tiny_anti (by decide))
  intro n hn A a
  exact base30 a (by decide) le_rfl

#print axioms denial90
#print axioms rigid94
end MIPStar.Connes.Phase3Obstruction

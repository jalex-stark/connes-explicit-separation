module

public import Connes.HeatChannels
public import Connes.HeatBound

@[expose] public section
/-! HEAT §7. Preserve the 50-bit conversion while taking the new pairing constant. -/
namespace MIPStar.Connes.Heat.Bound
open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d n r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem all_nine (g : Control B δ (r+31)) (hn : n = 2^14) : Paired B.G (tiny r) := by
  have a := g.active hn
  have hl : n ≤ 2^14 := by omega
  refine ⟨chain (B.channel n) 9,a.unit _,a.preserves _,⟨(tiny_pos _).le,?_,?_⟩,
    iterate_pair (six_pair B hl)⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    change hsNorm (X - chain (B.channel n) 9 X) ≤ 256 * Real.sqrt (cost B.G X) + tiny r
    have b := g.travel hn X hx 9
    rw [Nat.cast_ofNat] at b
    linarith only [b,tiny_shift r 31,tiny_pos (r+31),
      Real.sqrt_nonneg (cost B.G (chain (B.channel n) 9 X))]
  · intro X hx
    rw [← cost_egy]
    have z : Real.sqrt (cost B.G X) ≤ budget 0 1 := by
      rw [cost_egy,budget_zero]
      exact (matrixCoordinateEnergy_sqrt_le_hsNorm B.G X).trans
        ((hsNorm_le_matrixOpNorm X).trans hx)
    have t := a.follows 9 X hx
    rw [show tiny (r+31+9) = budget (r+8+32) 1 by rw [budget,mul_one]] at t
    have lim := g.lim
    have u := t.fast (by norm_num) z (Nat.zero_le _) (by norm_num; omega)
    rw [budget,mul_one] at u
    exact u.trans (tiny_anti (by omega))

theorem five (g : Control B δ (r+31)) (hn : n = 2^14) : Paired B.H (tiny r) := by
  have hc := SixGap.powers_le B
  refine ⟨matrixMarkovPowerCP B.powers n,matrixLazyMarkov_pow_one _ _,
    matrixLazyMarkov_pow_trace _ _,⟨(tiny_pos _).le,?_,?_⟩,first_pair (by omega) hc⟩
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
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+31) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+31))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

theorem both (g : Control B δ (r+31)) : Paired B.H (tiny r) ∧ Paired B.G (tiny r) :=
  ⟨five g rfl,all_nine g rfl⟩

#print axioms all_nine
#print axioms five
#print axioms both
end MIPStar.Connes.Heat.Bound

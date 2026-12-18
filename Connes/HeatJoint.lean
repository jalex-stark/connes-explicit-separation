module

public import Connes.HeatShear

@[expose] public section
/-! HEAT §4. The same estimate controls displacement of the entire cycle
and the norm for pairing the final power against a second test. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Weighted
open Accel (Global)
variable {d n : ℕ} [NeZero d] {B : Six d} {δ q : ℝ}

omit [NeZero d] in
theorem joint (a : Series B.H B.powers δ) (hδ : 0 ≤ δ)
    (Z : CMatrix d) (hz : matrixOpNorm Z ≤ 1) :
    Real.sqrt (cost B.powers Z) + Real.sqrt (cost B.shears Z) ≤
      10*Real.sqrt (cost B.G Z) + 6*δ := by
  have h := a.upper Z hz
  rw [total_eq] at h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [h,SixGap.shears_le B Z,SixGap.split_cost B Z,
    sq_nonneg (5*Real.sqrt (cost B.powers Z) - 8*Real.sqrt (cost B.shears Z)),
    Real.sq_sqrt (cost_pos B.powers Z),Real.sq_sqrt (cost_pos B.shears Z),
    Real.sq_sqrt (cost_pos B.G Z),cost_pos B.G Z,sq_nonneg (disp B.r Z),
    sq_nonneg δ,mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) hδ]

noncomputable def toll (e q : ℝ) := 156*e+4200*q

theorem reach (hn : n = 2^14) (a : Series B.H B.powers δ)
    (u : Global B.powers q) (v : Global B.shears q) (hd : 256*δ ≤ q)
    (Z : CMatrix d) (hz : matrixOpNorm Z ≤ 1) :
    hsNorm (Z-B.channel n Z) ≤ toll (Real.sqrt (cost B.G Z)) q ∧
    length B.powers n (B.half n Z) ≤ toll (Real.sqrt (cost B.G Z)) q := by
  let X := B.half n Z
  have hδ := (a.order 0).pos
  have hq : 0 ≤ q := by linarith only [hδ,hd]
  have z : disp B.r Z ≤ 6*Real.sqrt (cost B.G Z) :=
    disp_le_sqrt B.G Z 5 (k:=6) (by norm_num) (by norm_num)
  have r : hsNorm (Z-X) ≤ disp B.r Z + length B.shears n Z :=
    (rotate_dist _ _ _).trans (add_le_add le_rfl (dist _ _ _))
  have b : length B.powers n Z + hsNorm (Z-X) ≤ toll (Real.sqrt (cost B.G Z)) q := by
    unfold toll
    linarith only [z,hd,hq,r,joint a hδ Z hz,short hn u hq Z hz,short hn v hq Z hz]
  refine ⟨?_,(move B.powers n X Z).trans b⟩
  rw [Six.channel_eq]
  have t := triangle Z (heat B.powers n Z) (heat B.powers n X)
  rw [← map_sub] at t
  exact t.trans ((add_le_add (dist _ _ _) (matrixLazyMarkov_pow_hsNorm_le _ _ _)).trans b)

#print axioms joint
#print axioms reach
end MIPStar.Connes.Heat

module

public import Connes.Lines.Powers

@[expose] public section
/-! FINITE2.md §6. A single contraction can test all matched directions.
We smooth it by G before applying (16). For a matched direction v of
eigenvalue λ the auxiliary vector is δv/(1-λ), a contraction on the line. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown
noncomputable section

variable {m h : ℕ} [NeZero m] [NeZero h] (W : Fin h → UnitaryMatrix m)

omit [NeZero m] [NeZero h] in
theorem heat_real (n : ℕ) (t : ℝ) (X : CMatrix m) :
    heat W n (t • X) = t • heat W n X := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

/-- A quadratic test against the inverse of I-G on the chosen directions. -/
theorem dual (n : ℕ) (Y U V : CMatrix m) (hu : U - heat W n U = delta • V)
    (hn : hsNorm U ≤ hsNorm V) (he : Real.sqrt (matrixCoordinateEnergy W Y) ≤ err) :
    delta * (metric m).dot V Y ≤ delta * hsNorm V ^ 2 / 128 + 32 * n * err^2 := by
  have hy := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt (matrixCoordinateEnergy_nonneg _ _)] at hy
  have hY := (form_bounds W n Y).2.trans
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))
  have hb := (dot_cs U V).trans (mul_le_mul_of_nonneg_right hn (hsNorm_nonneg _))
  rw [← pow_two] at hb
  have h₁ : (metric m).dot Y (U - heat W n U) =
      delta * (metric m).dot V Y := by
    rw [hu,Form.scale',Form.flip]
  have h₂ : (metric m).dot U (Y - heat W n Y) =
      delta * (metric m).dot V Y := by
    rw [← h₁,Form.sub',Form.sub',← heat_adj,
      (metric m).flip U Y,(metric m).flip (heat W n U)]
  have h₃ : (metric m).dot U (U - heat W n U) ≤ delta * hsNorm V^2 := by
    rw [hu,Form.scale']
    exact mul_le_mul_of_nonneg_left hb delta_pos.le
  have h₄ := form_pos W n (Y - (1/64 : ℝ) • U)
  rw [map_sub,heat_real,sub_sub_sub_comm,← smul_sub,
    Form.sub,Form.scale,(metric m).sub' U,(metric m).sub' Y,Form.scale',Form.scale',
    h₁,h₂] at h₄
  linarith only [h₄,h₃,hY]

/-- Bound the loss of pairing incurred by applying (16) to the smoothed test. -/
theorem test_loss (X V Y : CMatrix m) (hn : hsNorm X ≤ hsNorm V)
    (hq : hsNorm (heat W steps X - Y) ≤
      1024 * Real.sqrt (matrixCoordinateEnergy W (heat W steps X)) + err) :
    (metric m).dot V (heat W steps X - Y) ≤ hsNorm V^2 / 128 + 64 * err^2 := by
  have he := (finiteUCP_matrixPower_energy_bound W steps X).trans
    (pow_le_pow_left₀ (hsNorm_nonneg _) hn 2)
  rw [steps_cast] at he
  have hb : Real.sqrt (matrixCoordinateEnergy W (heat W steps X)) ≤ hsNorm V / 2^18 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg (hsNorm_nonneg _) (by norm_num),?_⟩
    linarith only [he,sq_nonneg (hsNorm V)]
  have hc : hsNorm (heat W steps X - Y) ≤ hsNorm V / 256 + err := by
    linarith only [hq,hb]
  apply ((dot_cs _ _).trans (mul_le_mul_of_nonneg_left hc (hsNorm_nonneg V))).trans
  linarith only [sq_nonneg (hsNorm V / 16 - 8 * err)]

/-- A lower bound on the overlap forces small mass on the bad directions. -/
theorem test (hs : Twins.NormalSmooth W) (X U V : CMatrix m)
    (hx : matrixOpNorm X ≤ 1) (hn : hsNorm X ≤ hsNorm V)
    (hu : U - heat W steps U = delta • V) (ho : hsNorm U ≤ hsNorm V)
    (hp : hsNorm V^2 / 32 ≤ (metric m).dot V (heat W steps X)) :
    hsNorm V^2 ≤ (1/2)^246 := by
  obtain ⟨Y,_,hq,he⟩ := hs _ (heat_op W steps hx)
  rw [← err_eq] at hq he
  have hd := dual W steps Y U V hu ho he
  have ht := test_loss W X V Y hn hq
  rw [Form.sub'] at ht
  have hk := mul_le_mul_of_nonneg_left (show
      hsNorm V^2 / 32 - (metric m).dot V Y ≤ hsNorm V^2 / 128 + 64 * err^2 by
      linarith only [hp,ht]) delta_pos.le
  rw [steps_cast] at hd
  unfold err delta at hd hk
  linarith only [hd,hk]

#print axioms test

end
end MIPStar.Connes.Lines

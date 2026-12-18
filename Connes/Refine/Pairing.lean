module

public import Connes.Refine.Interface
public import Connes.Lines.Main

@[expose] public section
/-!
# Separating the two approximation tolerances

A parametric version of the dual test in Lines.Test. In the resulting
squared mass estimate only the output energy is multiplied by the number
of steps divided by the band separation. The distance error can be
correspondingly larger. The power and energy identities are from Lines.
-/

namespace MIPStar.Connes.Refine

open ThomGame.Analysis Crown
open Lines (form_bounds form_pos heat_real)

noncomputable section

variable {m h : ℕ} [NeZero m] [NeZero h] (W : Fin h → UnitaryMatrix m)
variable {δ e b : ℝ} {n : ℕ}

theorem dual (hδ : 0 ≤ δ) (Y U V : CMatrix m) (hu : U - heat W n U = δ • V)
    (hn : hsNorm U ≤ hsNorm V) (he : Real.sqrt (matrixCoordinateEnergy W Y) ≤ e) :
    δ * (metric m).dot V Y ≤ δ * hsNorm V ^ 2 / 128 + 32 * n * e^2 := by
  have hy := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt (matrixCoordinateEnergy_nonneg _ _)] at hy
  have hY := (form_bounds W n Y).2.trans
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))
  have hb := (dot_cs U V).trans (mul_le_mul_of_nonneg_right hn (hsNorm_nonneg _))
  rw [← pow_two] at hb
  have h₁ : (metric m).dot Y (U - heat W n U) =
      δ * (metric m).dot V Y := by
    rw [hu,Form.scale',Form.flip]
  have h₂ : (metric m).dot U (Y - heat W n Y) =
      δ * (metric m).dot V Y := by
    rw [← h₁,Form.sub',Form.sub',← heat_adj,
      (metric m).flip U Y,(metric m).flip (heat W n U)]
  have h₃ : (metric m).dot U (U - heat W n U) ≤ δ * hsNorm V^2 := by
    rw [hu,Form.scale']
    exact mul_le_mul_of_nonneg_left hb hδ
  have h₄ := form_pos W n (Y - (1/64 : ℝ) • U)
  rw [map_sub,heat_real,sub_sub_sub_comm,← smul_sub,
    Form.sub,Form.scale,(metric m).sub' U,(metric m).sub' Y,Form.scale',Form.scale',
    h₁,h₂] at h₄
  linarith only [h₄,h₃,hY]

theorem test_loss (hn : (2:ℝ)^36 ≤ n) (X V Y : CMatrix m) (hx : hsNorm X ≤ hsNorm V)
    (hq : hsNorm (heat W n X - Y) ≤
      1024 * Real.sqrt (matrixCoordinateEnergy W (heat W n X)) + b) :
    (metric m).dot V (heat W n X - Y) ≤ hsNorm V^2 / 128 + 64 * b^2 := by
  have he := (finiteUCP_matrixPower_energy_bound W n X).trans
    (pow_le_pow_left₀ (hsNorm_nonneg _) hx 2)
  have hl := mul_le_mul_of_nonneg_right hn (matrixCoordinateEnergy_nonneg W (heat W n X))
  have hb : Real.sqrt (matrixCoordinateEnergy W (heat W n X)) ≤ hsNorm V / 2^18 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg (hsNorm_nonneg _) (by norm_num),?_⟩
    linarith only [he,hl]
  have hc : hsNorm (heat W n X - Y) ≤ hsNorm V / 256 + b := by
    linarith only [hq,hb]
  apply ((dot_cs _ _).trans (mul_le_mul_of_nonneg_left hc (hsNorm_nonneg V))).trans
  linarith only [sq_nonneg (hsNorm V / 16 - 8 * b)]

theorem paired_mass (hn : (2:ℝ)^36 ≤ n) (hδ : 0 < δ)
    (X U V Y : CMatrix m) (hx : hsNorm X ≤ hsNorm V)
    (hu : U - heat W n U = δ • V) (ho : hsNorm U ≤ hsNorm V)
    (hp : hsNorm V^2 / 32 ≤ (metric m).dot V (heat W n X))
    (hq : hsNorm (heat W n X - Y) ≤
      1024 * Real.sqrt (matrixCoordinateEnergy W (heat W n X)) + b)
    (he : Real.sqrt (matrixCoordinateEnergy W Y) ≤ e) :
    hsNorm V^2 ≤ 4096 * b^2 + (2048 * n * e^2) / δ := by
  have hd := dual W hδ.le Y U V hu ho he
  have ht := test_loss W hn X V Y hx hq
  rw [Form.sub'] at ht
  have hk := mul_le_mul_of_nonneg_left (show
      hsNorm V^2 / 32 - (metric m).dot V Y ≤ hsNorm V^2 / 128 + 64 * b^2 by
      linarith only [hp,ht]) hδ.le
  rw [← sub_le_iff_le_add', le_div_iff₀ hδ]
  linarith only [hd,hk]

/-- Number of initial steps, long power and the two spectral thresholds. -/
def steps : ℕ := 2^79
def total : ℕ := steps * 2^7
def rho : ℝ := (1/2)^114
def delta : ℝ := (1/2)^121

theorem steps_cast : (steps : ℝ) = 2^79 := by simp only [steps,Nat.cast_pow,Nat.cast_ofNat]

theorem total_cast : (total : ℝ) = 2^86 := by
  rw [total,Nat.cast_mul,steps_cast,Nat.cast_pow,Nat.cast_ofNat,← pow_add]

theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem delta_pos : 0 < delta := by unfold delta; positivity
theorem rho_small : rho ≤ 1/1024 := by norm_num [rho]

theorem test (hs : NormalSmooth W) (X U V : CMatrix m)
    (hx : matrixOpNorm X ≤ 1) (hn : hsNorm X ≤ hsNorm V)
    (hu : U - heat W steps U = delta • V) (ho : hsNorm U ≤ hsNorm V)
    (hp : hsNorm V^2 / 32 ≤ (metric m).dot V (heat W steps X)) :
    hsNorm V^2 ≤ (1/2)^108 := by
  obtain ⟨Y,_,hq,he⟩ := hs _ (heat_op W steps hx)
  have hN : (2:ℝ)^36 ≤ steps := by norm_num [steps_cast]
  exact (paired_mass W hN delta_pos X U V Y hn hu ho hp hq he).trans (by
    norm_num [delta, steps_cast])

end
end MIPStar.Connes.Refine

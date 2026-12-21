import Connes.Phase3Obstruction.HaloArea
import Deprecated.Connes.Phase3Obstruction.HaloAverage

/-! Declarations formerly in `Connes.Phase3Obstruction.HaloArea` that no main theorem uses. -/

/-!
Multiple coarea estimates with a common threshold interval.
The bounds add with arbitrary nonnegative coefficients.
-/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open AltPort Crown Weighted MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
variable {d h : ℕ} [NeZero h] {B : Base d} {X P : CMatrix d} {r s c : ℝ}

noncomputable def focus (B : Base d) (X : CMatrix d) :=
  cost (fun _ : Fin 1 => B.t) X + 48*cost (fun _ : Fin 1 => B.r) X + 16*cost B.H X

theorem cut {z q : ℝ} (hp : IsStarProjection P) (hx : 0 ≤ X)
    (ht : disp B.t X ≤ 7/2*z) (hr : disp B.r X ≤ 6*q)
    (hl : Real.sqrt (cost B.H X) ≤ 90*q)
    (hs : 1000*z ≤ s) (hu : 100000*q ≤ s) (hm : hsNorm (P-X) ≤ s) :
    ∃ t ∈ Set.Icc (1/10:ℝ) (99/100),
      focus B (matrixSpectralCut X t) ≤ (18/5*z+3250*q)*s := by
  have hz : 0 ≤ z := by linarith only [ht,disp_pos B.t X]
  have hq : 0 ≤ q := by linarith only [hr,disp_pos B.r X]
  have hs₀ := (hsNorm_nonneg _).trans hm
  have a := coarea (fun _ : Fin 1 => B.t) hp hx (r:=7/4*z) (by
    rw [one]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by linarith only [pow_le_pow_left₀ (disp_pos _ _) ht 2]⟩)
    (by linarith only [hs,hz]) hm
  have b := coarea (fun _ : Fin 1 => B.r) hp hx (r:=3*q) (by
    rw [one]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by linarith only [pow_le_pow_left₀ (disp_pos _ _) hr 2]⟩)
    (by linarith only [hu,hq]) hm
  have l := coarea B.H hp hx hl (by linarith only [hu,hq]) hm
  have g := (a.join b (by norm_num : (0:ℝ) ≤ 48)).join l (by norm_num : (0:ℝ) ≤ 16)
  apply shadeSelect (by norm_num) (by norm_num) g.1
  apply g.2.trans
  norm_num [area]
  linarith only [mul_nonneg hz hs₀,mul_nonneg hq hs₀]

#print axioms cut
end MIPStar.Connes.Phase3Obstruction.Halo

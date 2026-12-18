module

public import Connes.WordPush.Words

@[expose] public section
/-! A midpoint in a unitary orbit realizes the energy drop exactly. -/
namespace MIPStar.Connes.WordPush

open Crown ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X Y Z : CMatrix d} {r e : ℝ}

def blend (Y Z : CMatrix d) := (1/2:ℝ) • (Y+Z)

theorem blend_op (hy : matrixOpNorm Y ≤ 1) (hz : matrixOpNorm Z ≤ 1) :
    matrixOpNorm (blend Y Z) ≤ 1 := by
  change ‖(1/2:ℝ) • (Y+Z)‖ ≤ 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  change ‖Y‖ ≤ 1 at hy
  change ‖Z‖ ≤ 1 at hz
  linarith only [norm_add_le Y Z,hy,hz]

theorem square (X Y : CMatrix d) :
    hsNorm (Y-X)^2 = hsNorm Y^2+hsNorm X^2 - 2*(metric d).dot X Y := by
  rw [←metric_self, (metric d).sub,(metric d).sub',(metric d).sub',
    (metric d).flip Y X,metric_self,metric_self]
  ring

theorem blend_energy (Y Z : CMatrix d) :
    hsNorm (blend Y Z)^2 =
      (hsNorm Y^2 + hsNorm Z^2)/2 - hsNorm (Z-Y)^2/4 := by
  rw [blend,←metric_self, (metric d).scale, (metric d).scale',
    (metric d).add,(metric d).add',(metric d).add', (metric d).flip Z Y,
    metric_self,metric_self,square]
  ring

theorem choose_step [NeZero h] (hc : e < cost U Y) :
    ∃ i, hsNorm (blend Y (act (U i)⁻¹ Y))^2 < hsNorm Y^2 - e := by
  by_contra! ht
  have hh (i) : disp (U i) Y ^ 2 ≤ 4*e := by
    have hi := ht i
    rw [blend_energy,act_norm,← show disp (U i)⁻¹ Y = hsNorm (act (U i)⁻¹ Y-Y) from rfl,disp_inv] at hi
    linarith only [hi]
  have hk := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hh i
  rw [cost_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hk
  have hl := mul_lt_mul_of_pos_left hc
    (show (0:ℝ) < Fintype.card (Fin h) from Nat.cast_pos.mpr Fintype.card_pos)
  rw [Fintype.card_fin] at hl
  linarith only [hl,hk]

end
end MIPStar.Connes.WordPush

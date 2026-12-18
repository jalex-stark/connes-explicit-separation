module

public import Connes.Accel.Potential
public import Connes.Weighted.Source

@[expose] public section
/-! For a mixture of conjugations, compare the weighted price after
transport with the original price plus the quadratic potential. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted FiveSharp
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {F : Chan d}

private def score (D : CMatrix d) (x y : UnitaryMatrix d) : Chan d →ₗ[ℝ] ℝ where
  toFun G := price x y (G (D^2)) + 16 * (metric d).dot (G D) D
  map_add' G H := by
    simp only [LinearMap.add_apply,map_add,(metric d).add]
    ring
  map_smul' r G := by
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,(metric d).scale]
    ring

private theorem shift_square (D : CMatrix d) (u : UnitaryMatrix d) :
    disp u D^2 = 2 * (hsNorm D^2 - (metric d).dot (act u D) D) := by
  rw [disp,← metric_self,(metric d).sub,(metric d).sub',(metric d).sub',
    (metric d).flip D (act u D),act_dot,metric_self]
  ring

theorem Mixed.price_le (h : Mixed F) {D : CMatrix d} (hd : IsSelfAdjoint D)
    (x y : UnitaryMatrix d) :
    price x y (F (D^2)) ≤ 2*price x y (D^2) + 8 * pot D (F D) := by
  have h0 : ∀ u : UnitaryMatrix d, score D x y (act u) ≤
      2*price x y (D^2) + 16*hsNorm D^2 := by
    intro u
    change price x y (act u (D^2)) + 16 * (metric d).dot (act u D) D ≤ _
    rw [price_act,price_sq _ _ hd,price_sq _ _ hd]
    have he : WeightedNear D (hsNorm ((x.val-y.val)*D)) x y := le_rfl
    have t := he.right u
    unfold WeightedNear at t
    have b := pow_le_pow_left₀ (hsNorm_nonneg _) t 2
    linarith only [b,shift_square D u,sq_nonneg (hsNorm ((x.val-y.val)*D) - 2*disp u D)]
  have v := h _ _ h0
  change price x y (F (D^2)) + 16 * (metric d).dot (F D) D ≤ _ at v
  linarith only [v,pot_bound D (F D)]

#print axioms Mixed.price_le
end
end MIPStar.Connes.Accel

import Connes.Phase3Obstruction.MeridianSites

/-! Control the two shifted distances and the one return
distance from the three available commutation tests. -/
namespace MIPStar.Connes.Phase3Obstruction.Meridian
open Crown AltPort ConnesSeven
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d : ℕ} {q : ℝ} {r s t : UnitaryMatrix d} {X : CMatrix d}

theorem change (A B C D : CMatrix d) :
    hsNorm (A-B)^2 ≤ 26/25*hsNorm (C-D)^2 + 52*(hsNorm (A-C)^2+hsNorm (B-D)^2) := by
  have t : hsNorm (A-B) ≤ hsNorm (A-C)+hsNorm (C-D)+hsNorm (B-D) := by
    have v := triangle A D B
    rw [hsNorm_sub_comm D B] at v
    linarith only [v,triangle A C D]
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) t 2,
    sq_nonneg (hsNorm (C-D)-25*(hsNorm (A-C)+hsNorm (B-D))),
    sq_nonneg (hsNorm (A-C)-hsNorm (B-D))]

theorem pairBound (A B X : CMatrix d) :
    hsNorm (A-B)^2 ≤ 2*hsNorm (A-X)^2 + 2*hsNorm (B-X)^2 := by
  have v := triangle A X B
  rw [hsNorm_sub_comm X B] at v
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) v 2,sq_nonneg (hsNorm (A-X)-hsNorm (B-X))]

theorem skew (a : cell s r X q) (b : cell t r X q) :
    hsNorm (act s (act r X)-act t (act r X))^2 ≤
      hsNorm (act s X-act t X)^2 + 2/25*(disp s X^2+disp t X^2)+23000000*q^2 := by
  have w := change (act s (act r X)) (act t (act r X)) (act r (act s X)) (act r (act t X))
  rw [←map_sub,act_norm] at w
  unfold cell at a b
  simp only [act_mul] at a b
  unfold disp
  linarith only [w,a,b,pairBound (act s X) (act t X) X,sq_nonneg q]

theorem along (a : cell s⁻¹ r X q) (b : cell t r X q) :
    hsNorm (act r X-act s (act t (act r X)))^2 ≤
      hsNorm (act t X-act s⁻¹ X)^2 + 2/25*(disp s X^2+disp t X^2)+23000000*q^2 := by
  have w := skew a b
  rw [disp_inv,hsNorm_sub_comm (act s⁻¹ X)] at w
  have k : hsNorm (act s⁻¹ (act r X)-act t (act r X)) =
      hsNorm (act r X-act s (act t (act r X))) := by
    rw [←act_norm s (act s⁻¹ (act r X)-act t (act r X)),map_sub,←act_mul,mul_inv_cancel]
    change hsNorm ((1:CMatrix d)*act r X*star (1:CMatrix d) - act s (act t (act r X))) = _
    simp
  rwa [k] at w

#print axioms along
end MIPStar.Connes.Phase3Obstruction.Meridian

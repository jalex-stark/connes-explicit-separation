import Connes.Phase3Obstruction.SpurInputs
import Connes.Phase3Obstruction.TangentReach

/-! For the cyclic triple of commutators, aggregate the differences
of the three inverse translates. Their squared differences sum
to at most three times the sum of their squared displacements. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open AltPort Crown Weighted Heat Finset ConnesSeven
set_option maxHeartbeats 970000
set_option maxRecDepth 16000
variable {d : ℕ}

theorem triple (A B C X : CMatrix d) :
    hsNorm (A-B)^2 + hsNorm (B-C)^2 + hsNorm (C-A)^2 ≤
      3*(hsNorm (A-X)^2 + hsNorm (B-X)^2 + hsNorm (C-X)^2) := by
  have h := (metric d).pos ((A-X)+(B-X)+(C-X))
  simp only [←metric_self,Form.add,Form.add',Form.sub,Form.sub'] at h ⊢
  linarith only [h]

theorem commute (x y : UnitaryMatrix d) (X : CMatrix d) :
    disp (ck x y) X ^ 2 ≤
      4*(disp x X^2 + disp y X^2) + 2*hsNorm (act x⁻¹ X - act y⁻¹ X)^2 := by
  have e : disp (ck x y) X = hsNorm (act x⁻¹ (act y⁻¹ X) - act y⁻¹ (act x⁻¹ X)) := by
    rw [disp,ck,←act_norm (x*y)⁻¹,map_sub,←act_mul,inv_mul_cancel_left,
      mul_inv_rev,mul_inv_rev,act_mul,act_mul]
  have g := triangle (act x⁻¹ (act y⁻¹ X)) (act x⁻¹ X) (act y⁻¹ (act x⁻¹ X))
  have h := triangle (act x⁻¹ X) (act y⁻¹ X) (act y⁻¹ (act x⁻¹ X))
  rw [←map_sub,act_norm] at g
  rw [←map_sub,act_norm,hsNorm_sub_comm X] at h
  have d : disp (ck x y) X ≤ disp x X + disp y X + hsNorm (act x⁻¹ X-act y⁻¹ X) := by
    rw [e,←disp_inv x,←disp_inv y,disp,disp]
    linarith only [g,h]
  have v := pow_le_pow_left₀ (disp_pos _ _) d 2
  linarith only [v,sq_nonneg (disp x X-disp y X),
    sq_nonneg (disp x X+disp y X-hsNorm (act x⁻¹ X-act y⁻¹ X))]

theorem shears (B : Base d) (X : CMatrix d) :
    24*cost B.shears X ≤ 15*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) := by
  have g := triple (act B.t⁻¹ X) (act B.u⁻¹ X) (act B.v⁻¹ X) X
  change _ ≤ 3*(disp B.t⁻¹ X ^ 2+disp B.u⁻¹ X ^ 2+disp B.v⁻¹ X ^ 2) at g
  rw [disp_inv,disp_inv,disp_inv] at g
  have l := cost_sum B.shears X
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at l
  change disp B.t X ^ 2 + (disp (ck B.t B.u) X ^ 2 + (disp (ck B.u B.v) X ^ 2 +
    (disp B.u X ^ 2 + (disp B.v X ^ 2 + disp (ck B.v B.t) X ^ 2)))) =
      4 * 6 * cost B.shears X at l
  linarith only [l,g,commute B.t B.u X,commute B.u B.v X,commute B.v B.t X]

#print axioms shears
end MIPStar.Connes.Phase3Obstruction.Fare

import Connes.Phase3Obstruction.LumenFinish

/-!
Keep the first moment of a mixed conjugation in the price estimate.
The potential already contains its squared displacement in addition
to the expected squared displacement. Adapt FarePrice using this slack.
-/
namespace MIPStar.Connes.Phase3Obstruction.Arc
open AltPort Crown Weighted Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 780000
set_option maxRecDepth 14000
variable {d : ℕ} {F : Chan d} {D : CMatrix d} {x y : UnitaryMatrix d}

def score (D : CMatrix d) (x y : UnitaryMatrix d) : Chan d →ₗ[ℝ] ℝ where
  toFun G := price x y (G (D^2)) + 8 * (metric d).dot (G D) D -
    2 * (metric d).dot ((x.val-y.val)*(G D)) ((x.val-y.val)*D)
  map_add' G H := by
    simp only [LinearMap.add_apply,map_add,mul_add,(metric d).add]
    ring
  map_smul' r G := by
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,
      mul_smul_comm,(metric d).scale]
    ring

theorem limit (W : CMatrix d) (x y : UnitaryMatrix d) :
    hsNorm ((x.val-y.val)*W)^2 ≤ 4*hsNorm W^2 := by
  have z := (metric d).pos (x.val*W+y.val*W)
  rw [sub_mul,←metric_self,(metric d).sub,(metric d).sub',(metric d).sub']
  rw [(metric d).add,(metric d).add',(metric d).add'] at z
  simp only [metric_self,hsNorm_unitary_mul] at z ⊢
  linarith only [z]

theorem point (hd : IsSelfAdjoint D) (u : UnitaryMatrix d) :
    score D x y (act u) ≤ 8*hsNorm D^2 - hsNorm ((x.val-y.val)*D)^2 := by
  let A := x.val-y.val
  have a := limit (act u D-D) x y
  rw [mul_sub,←metric_self,←metric_self,(metric d).sub,(metric d).sub',
    (metric d).sub',(metric d).sub,(metric d).sub',(metric d).sub',
    (metric d).flip D (act u D),(metric d).flip (A*D) (A*act u D),act_dot] at a
  simp only [metric_self] at a
  have b : price x y (act u (D^2)) = hsNorm (A*act u D)^2 := by
    rw [price_act,price_sq _ _ hd]
    change hsNorm ((x.val*u.val-y.val*u.val)*D)^2 = hsNorm (A*(u.val*D*(u⁻¹).val))^2
    rw [←sub_mul,mul_assoc,← mul_assoc A _ (u⁻¹).val,hsNorm_mul_unitary]
  change price x y (act u (D^2)) + 8*(metric d).dot (act u D) D -
    2*(metric d).dot (A*act u D) (A*D) ≤ _
  rw [b]
  unfold A at *
  linarith only [a]

theorem moment (h : Mixed F) (hd : IsSelfAdjoint D) (x y : UnitaryMatrix d) :
    let A := x.val-y.val
    price x y (F (D^2)) ≤ hsNorm (A*D)^2 +
      2*(metric d).dot (A*(F D-D)) (A*D) + 8*(hsNorm D^2-(metric d).dot (F D) D) := by
  intro A
  have k := h _ _ (point (x:=x) (y:=y) hd)
  change price x y (F (D^2)) + 8*(metric d).dot (F D) D -
    2*(metric d).dot (A*F D) (A*D) ≤ 8*hsNorm D^2-hsNorm (A*D)^2 at k
  rw [mul_sub,(metric d).sub,metric_self]
  linarith only [k]

#print axioms moment
end
end MIPStar.Connes.Phase3Obstruction.Arc

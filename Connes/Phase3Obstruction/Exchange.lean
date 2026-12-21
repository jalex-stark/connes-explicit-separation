import Connes.Phase3Obstruction.ThreeSigns
import Connes.Phase3Obstruction.Tip
import Connes.Phase3Obstruction.SmallBill

/-!
Use the comparison of Accel.MixedPrice with a different Young
inequality on the costly panels. For order, commutator, shear
and endpoint prices retain the original inequality.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central.Exchange
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Hinge Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 750000
noncomputable section
variable {d : ℕ} {F : Chan d}

private def score (D : CMatrix d) (x y : UnitaryMatrix d) : Chan d →ₗ[ℝ] ℝ where
  toFun G := price x y (G (D^2)) + 72 * (metric d).dot (G D) D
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

theorem priceTransfer (h : Mixed F) {D : CMatrix d} (hd : IsSelfAdjoint D)
    (x y : UnitaryMatrix d) :
    price x y (F (D^2)) ≤ 9/8*price x y (D^2) + 36 * pot D (F D) := by
  have h0 : ∀ u : UnitaryMatrix d, score D x y (act u) ≤
      9/8*price x y (D^2) + 72*hsNorm D^2 := by
    intro u
    change price x y (act u (D^2)) + 72 * (metric d).dot (act u D) D ≤ _
    rw [price_act,price_sq _ _ hd,price_sq _ _ hd]
    have he : WeightedNear D (hsNorm ((x.val-y.val)*D)) x y := le_rfl
    have t := he.right u
    unfold WeightedNear at t
    have b := pow_le_pow_left₀ (hsNorm_nonneg _) t 2
    linarith only [b,shift_square D u,sq_nonneg (hsNorm ((x.val-y.val)*D) - 16*disp u D)]
  have v := h _ _ h0
  change price x y (F (D^2)) + 72 * (metric d).dot (F D) D ≤ _ at v
  linarith only [v,pot_bound D (F D)]

variable {d : ℕ} {D X : CMatrix d} {ε L : ℝ} {B : Base d}

def Combo (D X : CMatrix d) (L : ℝ) : Prop :=
  Rate D X L ∧
    ∀ {u v : UnitaryMatrix d} {e : ℝ}, WeightedNear D e u v → price u v X ≤ 9/8*e^2 + 36*L

theorem combo {T : Chan d} (h : Mixed T) (hd : IsSelfAdjoint D)
    (hl : pot D (T D) ≤ L) : Combo D (T (D^2)) L := by
  refine ⟨standardRate h hd hl,?_⟩
  intro x y e w
  apply (priceTransfer h hd _ _).trans
  rw [price_sq _ _ hd]
  linarith only [hl,pow_le_pow_left₀ (hsNorm_nonneg _) w 2]

end
end MIPStar.Connes.Phase3Obstruction.Central.Exchange

import Connes.Phase3Obstruction.ThreeSigns
import Connes.Phase3Obstruction.CentralSchedule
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

theorem laneRate (u : Raw B D ε) (h : Combo D X L) (a b : Fin 5) (i j k n : Crown.Grid.F) :
    lane B a b i j k n X ≤
      (9/8*ε^2)*((sectionCost n j k)^2+(sectionCost n j (k+n*j))^2+2*arcY n^2)+144*L := by
  obtain ⟨p,q,r,t⟩ := arcBounds (u.section_data a b) n i j k
  have w : lane B a b i j k n X ≤ 9/8*(sectionCost n j k*ε)^2 + 36*L +
      (9/8*(arcY n*ε)^2 + 36*L + (9/8*(sectionCost n j (k+n*j)*ε)^2 + 36*L +
      (9/8*(arcY n*ε)^2 + 36*L))) := by
    rw [lane,LinearMap.sum_apply]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,sum_empty,add_zero]
    exact add_le_add (h.2 p) (add_le_add (h.2 q) (add_le_add (h.2 r) (h.2 t)))
  exact w.trans_eq (by ring)

theorem digitRate (u : Raw B D ε) (h : Combo D X L) (a b : Fin 5) (i j n : Crown.Grid.F) :
    avg (fun k => lane B a b i j k n X) ≤
      (9/4*ε^2)*((arcX n ^ 2 + 289080^2) + arcY n ^ 2)+144*L := by
  have t := avg_mono (fun k => laneRate u h a b i j k n)
  have e : avg (fun k => sectionCost n j (k+n*j)^2) = avg (fun k => sectionCost n j k^2) :=
    avg_equiv (Equiv.addRight (n*j)) (fun k => sectionCost n j k^2)
  rw [avg_add,avg_mul,avg_const,avg_add,avg_const,avg_add,e] at t
  linarith only [t,mul_le_mul_of_nonneg_right (costMean n j) (sq_nonneg ε)]

theorem panelRate (u : Raw B D ε) (h : Combo D X L) (a b : Fin 5) :
    panel B a b X ≤ 9/4*ε^2*524000000000+144*L := by
  rw [eval_panel]
  apply avg_le
  intro i
  apply avg_le
  intro j
  rw [avg_comm]
  apply (avg_mono (digitRate u h a b i j)).trans
  rw [avg_add,avg_mul,avg_const]
  exact add_le_add (mul_le_mul_of_nonneg_left arcMean (by positivity)) le_rfl

def shearRate (ε L : ℝ) := 1/2 * (2*(34500*ε)^2+8*L)
theorem shearBound (u : Raw B D ε) (h : Combo D X L) : shearPrice B X ≤ shearRate ε L :=
  mul_le_mul_of_nonneg_left (toll_le B.shears (fun p => h.1 (Central.endpointsTight u p)))
    (by norm_num : (0:ℝ) ≤ 1/2)

#print axioms panelRate
#print axioms shearBound
end
end MIPStar.Connes.Phase3Obstruction.Central.Exchange

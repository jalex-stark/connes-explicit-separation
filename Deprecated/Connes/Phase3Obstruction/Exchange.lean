import Connes.Phase3Obstruction.Exchange
import Deprecated.Connes.Phase3Obstruction.ThreeSigns
import Deprecated.Connes.Phase3Obstruction.CentralSchedule
import Deprecated.Connes.Phase3Obstruction.SmallBill

/-! Declarations formerly in `Connes.Phase3Obstruction.Exchange` that no main theorem uses. -/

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

variable {d : ℕ} {D X : CMatrix d} {ε L : ℝ} {B : Base d}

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

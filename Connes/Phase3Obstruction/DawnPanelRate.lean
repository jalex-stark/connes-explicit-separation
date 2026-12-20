import Connes.Phase3Obstruction.DawnCharge

/-! Evaluate the two horizontal probes, charging the inverse
by the same mean after translating the central index. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset Hinge
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
variable {d : ℕ} {D X : CMatrix d} {x y z : UnitaryMatrix d} {a b v h o μ δ L : ℝ}

theorem panelRate (f : Fare.RateAt D X L (11/10) 44)
    (p : ModelAt D x y z a b v h o μ δ) (dx : disp x D ≤ μ)
    (ox : WeightedNear D o (x^19) 1) :
    gridPrice (head z y) x y X ≤ 11/5*charge a b v h o μ δ+88*L := by
  let t (n j k : F) := fee a b v h o μ δ n j k^2
  have u (i j k n : F) :
      edge (head z y) x y i j k n X ≤ 11/10*(t n j k+t n j (k+n*j))+88*L := by
    obtain ⟨l,r⟩ := both p dx ox n i j k
    rw [edge,LinearMap.add_apply]
    exact (add_le_add (f l) (f r)).trans_eq (by unfold t;ring)
  have m (i j : F) :
      avg (fun k => avg (fun n => edge (head z y) x y i j k n X)) ≤
        11/5*avg (fun k => avg (fun n => t n j k))+88*L := by
    have e (n : F) : avg (fun k => t n j (k+n*j)) = avg (t n j) :=
      avg_equiv (Equiv.addRight (n*j)) (t n j)
    have v (n : F) : avg (fun k => edge (head z y) x y i j k n X) ≤
        11/5*avg (t n j)+88*L := by
      apply (avg_mono (fun k => u i j k n)).trans_eq
      rw [avg_add,avg_const,avg_mul,avg_add,e]
      ring
    have g := avg_mono v
    rw [avg_add,avg_mul,avg_const] at g
    rw [avg_comm,avg_comm (fun k n => t n j k)]
    exact g
  rw [evalGrid]
  apply avg_le
  intro i
  apply (avg_mono (m i)).trans
  rw [avg_add,avg_mul,avg_const]
  exact add_le_add (mul_le_mul_of_nonneg_left (fullMean _ _ _ _ _ _ _) (by norm_num)) le_rfl

#print axioms panelRate
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide

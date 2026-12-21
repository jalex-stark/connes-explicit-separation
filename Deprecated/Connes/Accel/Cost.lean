import Connes.Accel.Cost
import Deprecated.Connes.Weighted.Bundle

/-! Declarations formerly in `Connes.Accel.Cost` that no main theorem uses. -/

/-! Total test cost. The contribution of each averaging step is
linear in its Dirichlet energy at D. The initial relation price is
charged once at each place, independent of its path length. -/
namespace MIPStar.Connes.Accel

open AltPort Crown Weighted FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d n k : ℕ} [NeZero d] {D : CMatrix d} {B : Base d} {e : ℝ}

theorem charge_cost (t : Tested B D e) (hd : IsSelfAdjoint D) (n k : ℕ) :
    charge B n k (D^2) ≤ (Fintype.card (Place n k):ℝ) *
      (2*e^2 + 8*((k+1:ℝ)*bill B D n)) := by
  rw [charge_eq]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun w (_ : w ∈ (Finset.univ : Finset (Place n k))) =>
      point_cost t hd w

#print axioms charge_cost
end
end MIPStar.Connes.Accel

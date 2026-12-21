import Connes.Phase3Obstruction.Levels
import Deprecated.Connes.Phase3Obstruction.Meter

/-! Declarations formerly in `Connes.Phase3Obstruction.Levels` that no main theorem uses. -/

/-! Earlier cycles tolerate larger errors. Doubling the allowance
for every eight remaining cycles gives a summable charge. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 680000
set_option maxRecDepth 12000

theorem levelFin (k : ℕ) : ∑ i : Fin (k+1), levelFee (k-i.val) ≤ 32/3 := by
  have t := levelBound (k+1)
  rw [← Fin.sum_univ_eq_sum_range] at t
  have h : ∑ i : Fin (k+1), levelFee (k-i.val) = ∑ i : Fin (k+1), levelFee i.val := by
    apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (k+1)))
    intro i
    change levelFee (k-i.val) = levelFee i.rev.val
    rw [Fin.val_rev,show k+1-(i.val+1) = k-i.val by omega]
  exact h.trans_le t

#print axioms levelFin
end MIPStar.Connes.Phase3Obstruction

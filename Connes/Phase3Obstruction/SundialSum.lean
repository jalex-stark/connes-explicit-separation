import Connes.Phase3Obstruction.SundialAngles

/-! Combine the three angles in the form used by FlintGap. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Crown Crown.Grid AltPort FiveSharp Weighted Accel ConnesSeven Residue Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Dawn (Prefix word chart lineY angle factor flatPrefix)
open Oriented (pairMeanEq pairPrice all)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
variable {d : ℕ} {c : Prefix d} {x y z : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {p : F → F → F → ℝ}

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

set_option maxHeartbeats 1100000 in
theorem fiveMean (b : Form E) (X : E) (R : Fin 5 → E) (δ : ℝ)
    (np : ∀ i, 0 ≤ b.dot X (R i))
    (fixed : 75311/100000*b.dot (R 0) (R 0) + 75311/100000*b.dot (R 1) (R 1) ≤
      b.dot (R 0 + R 1) (R 0 + R 1) + 1690000*δ^2)
    (pair : ∀ i j : Fin 5, i.val ≤ 1 → 2 ≤ j.val → 82906/100000*b.dot (R i) (R i) + 62757/100000*b.dot (R j) (R j) ≤
      b.dot (R i + R j) (R i + R j) + 801000*δ^2)
    (better : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val →
      99254/100000*b.dot (R i) (R i) + 99254/100000*b.dot (R j) (R j) ≤
      b.dot (R i + R j) (R i + R j) + 819000*δ^2)
    (single : ∀ i, b.dot (R i) (R i) ≥
      159/160 * b.dot X (R i) - 80*δ^2) :
    10/42*b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) + 9100000*δ^2 := by
  have all := add_le_add
    (add_le_add (add_le_add fixed (pair 0 2 (by decide) (by decide))) (add_le_add (pair 0 3 (by decide) (by decide)) (pair 0 4 (by decide) (by decide))))
    (add_le_add (add_le_add (pair 1 2 (by decide) (by decide)) (pair 1 3 (by decide) (by decide))) (add_le_add (pair 1 4 (by decide) (by decide))
      (add_le_add (better 2 3 (by decide) (by decide))
      (add_le_add (better 2 4 (by decide) (by decide)) (better 3 4 (by decide) (by decide))))))
  have s := add_le_add (add_le_add (single 0) (single 1))
    (add_le_add (single 2) (add_le_add (single 3) (single 4)))
  have m : ∑ i, R i = R 0 + (R 1 + (R 2 + (R 3 + R 4))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  rw [m]
  simp only [b.add, b.add'] at all ⊢
  linarith only [all,s,b.pos (R 0),b.pos (R 1),b.pos (R 2),b.pos (R 3),b.pos (R 4),np 0,np 1,np 2,np 3,np 4,sq_nonneg δ]

#print axioms fiveMean

end
end MIPStar.Connes.Phase3Obstruction.Sundial

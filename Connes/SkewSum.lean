module

public import Connes.SkewSelf
public import Connes.SkewFlat

@[expose] public section
/-! SKEW §5. The two fixed letters carry the smaller cost
on all six mixed pairs. The remaining three pairs are flat. -/
namespace MIPStar.Connes.Skew
open Crown Grid ThomGame.Analysis Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

set_option maxHeartbeats 1100000 in
theorem five (b : Form E) (X : E) (R : Fin 5 → E) (δ : ℝ)
    (np : ∀ i, 0 ≤ b.dot X (R i))
    (pair : ∀ i j, 5/6*b.dot X (R i) + 2/3*b.dot X (R j) ≤
      (33/32)^2 * b.dot (R i + R j) (R i + R j) + 520000000*δ^2)
    (better : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val →
      63/64*b.dot X (R i) + 63/64*b.dot X (R j) ≤
      (33/32)^2 * b.dot (R i + R j) (R i + R j) + 520000000*δ^2)
    (single : ∀ i, b.dot (R i) (R i) ≤
      (4097/4096)^2 * b.dot X (R i) + 50000*δ^2) :
    1/20*b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) + 5000000000*δ^2 := by
  have h : 3/4*b.dot X (R 0) + 3/4*b.dot X (R 1) ≤
      (33/32)^2 * b.dot (R 0 + R 1) (R 0 + R 1) + 520000000*δ^2 := by
    have v := pair 1 0
    rw [add_comm (R 1) (R 0)] at v
    linarith only [pair 0 1,v]
  have all := add_le_add
    (add_le_add (add_le_add h (pair 0 2)) (add_le_add (pair 0 3) (pair 0 4)))
    (add_le_add (add_le_add (pair 1 2) (pair 1 3)) (add_le_add (pair 1 4)
      (add_le_add (better 2 3 (by decide) (by decide))
      (add_le_add (better 2 4 (by decide) (by decide)) (better 3 4 (by decide) (by decide))))))
  have s := add_le_add (add_le_add (single 0) (single 1))
    (add_le_add (single 2) (add_le_add (single 3) (single 4)))
  have m : ∑ i, R i = R 0 + (R 1 + (R 2 + (R 3 + R 4))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  rw [m]
  simp only [b.add, b.add'] at all ⊢
  linarith only [all,s,np 0,np 1,np 2,np 3,np 4,sq_nonneg δ]

#print axioms five
end MIPStar.Connes.Skew

import Connes.Phase3Obstruction.Start

/-!
A smaller positive charge for the five lamp averages. Keep the separate
errors through the last summation, instead of replacing each panel by
the entire lamp cost. The 10 off-diagonal and 5 diagonal terms below
are the ones used by FiveSharp/Five.lean. The local estimates are from
Accel/LampMean.lean and Accel/MeanTransfer.lean.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
noncomputable section

def off {E : Type*} [Add E] (v : Fin 5 → Fin 5 → E) :=
  (v 0 1 + v 0 2 + (v 0 3 + v 0 4)) +
    (v 1 2 + v 1 3 + (v 1 4 + (v 2 3 + (v 2 4 + v 3 4))))

def diag {E : Type*} [Add E] (v : Fin 5 → Fin 5 → E) :=
  v 0 0 + v 1 1 + (v 2 2 + (v 3 3 + v 4 4))

theorem offPos (v : Fin 5 → Fin 5 → ℝ) (hv : ∀ i j, 0 ≤ v i j) : 0 ≤ off v :=
  add_nonneg
    (add_nonneg (add_nonneg (hv 0 1) (hv 0 2)) (add_nonneg (hv 0 3) (hv 0 4)))
    (add_nonneg (add_nonneg (hv 1 2) (hv 1 3))
      (add_nonneg (hv 1 4) (add_nonneg (hv 2 3) (add_nonneg (hv 2 4) (hv 3 4)))))

theorem diagPos (v : Fin 5 → Fin 5 → ℝ) (hv : ∀ i j, 0 ≤ v i j) : 0 ≤ diag v :=
  add_nonneg (add_nonneg (hv 0 0) (hv 1 1))
    (add_nonneg (hv 2 2) (add_nonneg (hv 3 3) (hv 4 4)))

theorem sumPanel {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E) (X : E)
    (R : Fin 5 → E) (v : Fin 5 → Fin 5 → ℝ) (hv : ∀ i j, 0 ≤ v i j)
    (pairs : ∀ i j, 49/64 * b.dot X (R i + R j) ≤
      factor ^ 2 * b.dot (R i + R j) (R i + R j) + 6 * 4097 * (4 * v i j))
    (single : ∀ i, b.dot (R i) (R i) ≤ factor ^ 2 * b.dot X (R i) + 3 * 4097 * (4 * v i i)) :
    1/20 * b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) +
      100 * (1024 * off v + 1536 * diag v) := by
  have p := add_le_add
    (add_le_add (add_le_add (pairs 0 1) (pairs 0 2)) (add_le_add (pairs 0 3) (pairs 0 4)))
    (add_le_add (add_le_add (pairs 1 2) (pairs 1 3))
      (add_le_add (pairs 1 4) (add_le_add (pairs 2 3) (add_le_add (pairs 2 4) (pairs 3 4)))))
  have s := add_le_add (add_le_add (single 0) (single 1))
    (add_le_add (single 2) (add_le_add (single 3) (single 4)))
  have h₁ : 0 ≤ off v := offPos v hv
  have h₂ : 0 ≤ diag v := diagPos v hv
  have m : ∑ i, R i = R 0 + (R 1 + (R 2 + (R 3 + R 4))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  have hp := b.pos (∑ i, R i)
  rw [m] at hp ⊢
  simp only [b.add, b.add'] at p hp ⊢
  unfold factor at p s
  unfold off at h₁ ⊢
  unfold diag at h₂ ⊢
  linarith only [p,s,hp,h₁,h₂]

#print axioms sumPanel
end
end MIPStar.Connes.Phase3Obstruction

module

public import Connes.FiveSharp.Transport

@[expose] public section
/-!
# Five cyclic averages with squared transport error

The summation follows Crown.Form.five. The relative losses now appear on
the pair and diagonal inequalities. In the combined estimate the coefficient
of the energy is 4(49/64) − 3 factor⁴, leaving room for a lower bound 1/20.
-/

namespace MIPStar.Connes.FiveSharp

open Crown Crown.Grid ThomGame.Analysis Finset

theorem five {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E) (X : E)
    (R : Fin 5 → E) (e : ℝ)
    (pairs : ∀ i j, 49 / 64 * b.dot X (R i + R j) ≤
      factor ^ 2 * b.dot (R i + R j) (R i + R j) + 6 * 4097 * e ^ 2)
    (single : ∀ i, b.dot (R i) (R i) ≤ factor ^ 2 * b.dot X (R i) + 3 * 4097 * e ^ 2) :
    1 / 20 * b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) + 524288 * e ^ 2 := by
  have p := add_le_add
    (add_le_add (add_le_add (pairs 0 1) (pairs 0 2)) (add_le_add (pairs 0 3) (pairs 0 4)))
    (add_le_add (add_le_add (pairs 1 2) (pairs 1 3))
      (add_le_add (pairs 1 4) (add_le_add (pairs 2 3) (add_le_add (pairs 2 4) (pairs 3 4)))))
  have s := add_le_add (add_le_add (single 0) (single 1))
    (add_le_add (single 2) (add_le_add (single 3) (single 4)))
  have m : ∑ i, R i = R 0 + (R 1 + (R 2 + (R 3 + R 4))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  have hp := b.pos (∑ i, R i)
  rw [m] at hp ⊢
  simp only [b.add, b.add'] at p hp ⊢
  unfold factor at p s
  linarith only [p, s, hp, sq_nonneg e]

variable {d : ℕ} {B : Base d} {δ : ℝ}

/-- The bound using only section shifts on the specified matrix. -/
theorem lap_pointwise (B : Base d) (X : CMatrix d) {e : ℝ}
    (h : ∀ i j, Shift e (B.H i) (B.H j) X) :
    1 / 20 * (metric d).dot X (B.lap X) ≤ hsNorm (B.lap X) ^ 2 + 524288 * e ^ 2 := by
  rw [← metric_self]
  exact five (metric d) X (fun i => loss (B.H i) X) e
    (fun i j => pair_bound (h i j)) (fun i => diagonal_bound (h i i))

/-- The squared error in the unexpanded five-summand Laplacian. -/
theorem lap_gap (u : B.Inputs δ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    1 / 20 * (metric d).dot X (B.lap X) ≤
      hsNorm (B.lap X) ^ 2 + 524288 * (40960 * (512 * δ)) ^ 2 :=
  lap_pointwise B X (fun i j => shift_of_local (u.local19 i j) hx)

end MIPStar.Connes.FiveSharp

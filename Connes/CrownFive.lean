module

public import Connes.CrownQuadratic

@[expose] public section
/-! CROWN §2, FINITE2 (4). Add the ten inequalities and remove the three
extra copies of each single square. There are five cyclic subgroups. -/
namespace MIPStar.Connes.Crown

open Finset ThomGame.Analysis Grid

theorem Form.five {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E) (X : E)
    (F : Fin 5 → E) (η ε : ℝ)
    (pairs : ∀ i j, 49/64*b.dot X (F i+F j) ≤ b.dot (F i+F j) (F i+F j) + ε)
    (single : ∀ i, b.dot (F i) (F i) ≤ b.dot X (F i) + η) :
    1/16 * b.dot X (∑ i, F i) ≤ b.dot (∑ i, F i) (∑ i, F i) + 10*ε + 15*η := by
  have p := add_le_add
    (add_le_add (add_le_add (pairs 0 1) (pairs 0 2)) (add_le_add (pairs 0 3) (pairs 0 4)))
    (add_le_add (add_le_add (pairs 1 2) (pairs 1 3))
      (add_le_add (pairs 1 4) (add_le_add (pairs 2 3) (add_le_add (pairs 2 4) (pairs 3 4)))))
  have s := add_le_add (add_le_add (single 0) (single 1))
    (add_le_add (single 2) (add_le_add (single 3) (single 4)))
  have m : ∑ i, F i = F 0 + (F 1 + (F 2 + (F 3 + F 4))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  rw [m]
  simp only [b.add, b.add'] at p ⊢
  linarith only [p,s]

noncomputable section

namespace Base

variable {d : ℕ} [NeZero d] {δ : ℝ} {B : Base d}

/-- Sum of the five symmetrized residuals. -/
def lap (B : Base d) (X : CMatrix d) := ∑ i, loss (B.H i) X

omit [NeZero d] in
theorem Inputs.local19 (h : B.Inputs δ) (i j : Fin 5) :
    Local (512*δ) (B.H i) (B.H j) :=
  ⟨h.pairs i j,(h.orders i).mono (by linarith [h.pos]),(h.orders j).mono (by linarith [h.pos])⟩

/-- Robust operator inequality in the original, unexpanded matrix algebra. -/
theorem Inputs.positive_gap (h : B.Inputs δ) (hd : 81920*(512*δ) ≤ 1) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    1/16 * (metric d).dot X (B.lap X) ≤ hsNorm (B.lap X)^2 + 2^33*δ := by
  rw [← metric_self]
  have u := Form.five (metric d) X (fun i => loss (B.H i) X) (409600*(512*δ))
    (819200*(512*δ)) (fun i j => (h.local19 i j).quadratic hx hd)
    (fun i => (h.local19 i i).diagonal hx hd)
  unfold lap
  linarith only [u,h.pos]

#print axioms Inputs.positive_gap

end Base

end
end MIPStar.Connes.Crown

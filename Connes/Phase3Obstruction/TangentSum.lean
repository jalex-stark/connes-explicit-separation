import Connes.Phase3Obstruction.TangentAngles
/-!
Combine the three angle estimates as in SkewSum. The symmetric
coefficient 737/1000 suffices on the first pair and permits a single
orientation of every section. Combine the resulting lower bounds on squared losses using the reverse
axis estimate.
-/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Crown.Grid Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

open Central (axes corners)

theorem sumAngles {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E) (X : E)
    (R : Fin 5 → E) (v w : Fin 5 → Fin 5 → ℝ) (p : Fin 5 → ℝ)
    (hv : 0 ≤ off v) (hw : 0 ≤ corners w) (hp : 0 ≤ axes p)
    (np : ∀ i, 0 ≤ b.dot X (R i))
    (pair : ∀ i j,
      let A := b.dot (R i) (R i)
      let B := b.dot (R j) (R j)
      let L := b.dot (R i + R j) (R i + R j)
      (737/1000*A + 737/1000*B ≤ L + 35*v i j) ∧
      (815/1000*A + 634/1000*B ≤ L + 35*v i j) ∧
      (954/1000*A + 954/1000*B ≤ L + 35*v i j + 648*w i j))
    (single : ∀ i, b.dot (R i) (R i) ≥ 159/160*b.dot X (R i) - 40*p i) :
    10/58*b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) +
      35*(off v + 2*axes p + 31*corners w) := by
  have ht := add_le_add
    (add_le_add (add_le_add (pair 0 1).1 (pair 0 2).2.1)
      (add_le_add (pair 0 3).2.1 (pair 0 4).2.1))
    (add_le_add (add_le_add (pair 1 2).2.1 (pair 1 3).2.1)
      (add_le_add (pair 1 4).2.1 (add_le_add (pair 2 3).2.2
        (add_le_add (pair 2 4).2.2 (pair 3 4).2.2))))
  have hs := add_le_add (add_le_add (single 0) (single 1))
    (add_le_add (single 2) (add_le_add (single 3) (single 4)))
  have m : ∑ i, R i = R 0 + (R 1 + (R 2 + (R 3 + R 4))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
    rfl
  rw [m]
  simp only [b.add,b.add'] at ht ⊢
  unfold off at hv ⊢
  unfold axes at hp ⊢
  unfold corners at hw ⊢
  linarith only [ht,hs,b.pos (R 0),b.pos (R 1),hv,hw,hp,np 0,np 1,np 2,np 3,np 4]

#print axioms sumAngles
end
end MIPStar.Connes.Phase3Obstruction.Tangent

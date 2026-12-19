import Connes.Phase3Obstruction.CrossPrice
import Connes.Phase3Obstruction.PlainRate

/-!
Combine the three angle estimates as in SkewSum. The symmetric
coefficient 49/64 suffices on the first pair and permits a single
orientation of every section. Keep each local error separate.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

def corners {E : Type*} [Add E] (w : Fin 5 → Fin 5 → E) :=
  w 2 3 + (w 2 4 + w 3 4)

def axes {E : Type*} [Add E] (p : Fin 5 → E) :=
  p 0 + p 1 + (p 2 + (p 3 + p 4))

theorem sumAngles {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E) (X : E)
    (R : Fin 5 → E) (v w : Fin 5 → Fin 5 → ℝ) (p : Fin 5 → ℝ)
    (hv : 0 ≤ off v) (hw : 0 ≤ corners w) (hp : 0 ≤ axes p)
    (np : ∀ i, 0 ≤ b.dot X (R i))
    (pair : ∀ i j,
      let A := b.dot X (R i)
      let B := b.dot X (R j)
      let L := (33/32)^2 * b.dot (R i + R j) (R i + R j)
      (49/64*A + 49/64*B ≤ L + 808*v i j) ∧
      (5/6*A + 2/3*B ≤ L + 808*v i j) ∧
      (63/64*A + 63/64*B ≤ L + 808*v i j + 6480*w i j))
    (single : ∀ i, b.dot (R i) (R i) ≤ 161/160*b.dot X (R i) + 80*p i) :
    1/20*b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) +
      100*(8*off v + 3*axes p + 62*corners w) := by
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
  linarith only [ht,hs,hv,hw,hp,np 0,np 1,np 2,np 3,np 4]

#print axioms sumAngles
end
end MIPStar.Connes.Phase3Obstruction.Central

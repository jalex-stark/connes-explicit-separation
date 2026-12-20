import Connes.Phase3Obstruction.DawnAngles

/-! Combine the ten line estimates, paying once per occurrence of
a rightmost generator. The reverse-axis step uses only seven units
of the order test for each generator. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn
open Crown AltPort Weighted Finset
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

def bill (v w : Fin 5 → Fin 5 → ℝ) (p : Fin 5 → ℝ) :=
  20*v 0 1 + 15*(v 0 2 + v 0 3 + v 0 4 + v 1 2 + v 1 3 + v 1 4) +
  37*(w 2 3 + w 2 4 + w 3 4) +
  (7*p 0 + 58*p 1 + 109*p 2 + 128*p 3 + 147*p 4)

theorem sumAngles {E : Type*} [AddCommGroup E] [Module ℝ E] (b : Form E) (X : E)
    (R : Fin 5 → E) (v w : Fin 5 → Fin 5 → ℝ) (p : Fin 5 → ℝ)
    (np : ∀ i, 0 ≤ b.dot X (R i)) (hp : ∀ i, 0 ≤ p i)
    (first : 7138/10000*b.dot (R 0) (R 0) + 7138/10000*b.dot (R 1) (R 1) ≤
      b.dot (R 0 + R 1) (R 0 + R 1) + (20*v 0 1+51*p 1))
    (pair : ∀ i j, 8205/10000*b.dot (R i) (R i) + 6181/10000*b.dot (R j) (R j) ≤
      b.dot (R i + R j) (R i + R j) + (15*v i j+51*p j))
    (flat : ∀ i j, 9703/10000*b.dot (R i) (R i) + 9703/10000*b.dot (R j) (R j) ≤
      b.dot (R i + R j) (R i + R j) + (37*w i j+19*p j))
    (single : ∀ i, b.dot (R i) (R i) ≥ 159/160*b.dot X (R i) - 40*p i) :
    10/58*b.dot X (∑ i, R i) ≤ b.dot (∑ i, R i) (∑ i, R i) + bill v w p := by
  have ht := add_le_add
    (add_le_add (add_le_add first (pair 0 2)) (add_le_add (pair 0 3) (pair 0 4)))
    (add_le_add (add_le_add (pair 1 2) (pair 1 3))
      (add_le_add (pair 1 4) (add_le_add (flat 2 3) (add_le_add (flat 2 4) (flat 3 4)))))
  have hs := add_le_add (add_le_add (single 0) (single 1))
    (add_le_add (single 2) (add_le_add (single 3) (single 4)))
  have m : ∑ i, R i = R 0 + (R 1 + (R 2 + (R 3 + R 4))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
    rfl
  rw [m]
  simp only [b.add,b.add',bill] at ht ⊢
  linarith only [ht,hs,b.pos (R 0),b.pos (R 1),b.pos (R 2),b.pos (R 3),b.pos (R 4),
    hp 0,hp 1,hp 2,hp 3,hp 4,np 0,np 1,np 2,np 3,np 4]

#print axioms sumAngles
end
end MIPStar.Connes.Phase3Obstruction.Dawn

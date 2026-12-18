module

public import Connes.SquareMate

@[expose] public section
/-! CREST §2. Budgeted algebra on the vector before cutting. A right
factor costs twice its mirror error. Left multiplication is free. -/
namespace MIPStar.Connes.Crest

open Square
noncomputable section
variable {d k i j : ℕ} {η : ℝ} {Z : Rect d k} {a b c : U d} {x y : U k}

def Bound (Z : Rect d k) (η : ℝ) (i : ℕ) (a b : U d) := AtVec Z (i*η) a b

def Moves (Z : Rect d k) (η : ℝ) (i : ℕ) (a : U d) (x : U k) := Step (i*η) Z Z a x

theorem moves (h : Step η Z Z a x) : Moves Z η 1 a x := by simpa [Moves] using h

theorem Moves.inv (h : Moves Z η i a x) : Moves Z η i a⁻¹ x⁻¹ := Step.inv h

theorem Moves.mul (h : Moves Z η i a x) (g : Moves Z η j b y) :
    Moves Z η (i+j) (a*b) (x*y) := by
  rw [Moves,Nat.cast_add,add_mul]
  exact Step.comp h g

theorem Moves.weaken (h : Moves Z η i a x) (p : i ≤ j) (e : 0 ≤ η) :
    Step (j*η) Z Z a x :=
  Step.mono h (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p) e)

namespace Bound

theorem weaken (h : Bound Z η i a b) (p : i ≤ j) (e : 0 ≤ η) :
    Bound Z η j a b :=
  AtVec.mono h (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p) e)

theorem same (Z : Rect d k) (η : ℝ) (x : U d) : Bound Z η 0 x x := by
  simpa [Bound] using AtVec.refl Z x

theorem symm (h : Bound Z η i a b) : Bound Z η i b a := AtVec.symm h

theorem trans (h : Bound Z η i a b) (g : Bound Z η j b c) :
    Bound Z η (i+j) a c := by
  rw [Bound,Nat.cast_add,add_mul]
  exact AtVec.trans h g

theorem left (h : Bound Z η i a b) (t : U d) : Bound Z η i (t*a) (t*b) := AtVec.left h t

theorem right (h : Bound Z η i a b) (q : Moves Z η j c x) :
    Bound Z η (i+2*j) (a*c) (b*c) := by
  rw [Bound,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]
  exact AtVec.right h q

theorem mul {l : ℕ} {t : U d} (h : Bound Z η i a b) (g : Bound Z η j c t)
    (q : Moves Z η l c x) : Bound Z η (i+2*l+j) (a*c) (b*t) :=
  (h.right q).trans (g.left b)

theorem inv (h : Bound Z η i a b) (q : Moves Z η j a x) :
    Bound Z η (i+2*j) a⁻¹ b⁻¹ := by
  have e := ((h.symm.right q.inv).left b⁻¹)
  rw [inv_mul_cancel_left,mul_inv_cancel,mul_one] at e
  exact e

theorem strip (h : Bound Z η i (a*b⁻¹) 1) (q : Moves Z η j b x) :
    Bound Z η (i+2*j) a b := by
  have e := h.right q
  rw [inv_mul_cancel_right,one_mul] at e
  exact e

theorem conjugate (h : Bound Z η i a 1) (q : Moves Z η j b x) :
    Bound Z η (i+2*j) (b*a*b⁻¹) 1 := by
  have e := (h.left b).right q.inv
  rw [mul_one,mul_inv_cancel] at e
  exact e

theorem flip (h : Bound Z η i a 1) : Bound Z η i a⁻¹ 1 := by
  have e := h.symm.left a⁻¹
  rwa [mul_one,inv_mul_cancel] at e

theorem prod (h : Bound Z η i a 1) (g : Bound Z η j b 1) :
    Bound Z η (j+i) (a*b) 1 := by
  have e := g.left a
  rw [mul_one] at e
  exact e.trans h

end Bound

#print axioms Bound.inv
#print axioms Bound.prod

end
end MIPStar.Connes.Crest

module

public import Connes.AltMarkov
public import Connes.CrownSpec
public import Connes.GyzInterface

@[expose] public section
/-! SQUARES §5, FINITE2 §1. The group metric in both conversions is the unsquared
normalized Hilbert–Schmidt norm. This file also identifies the GYZ and scratch norms. -/

namespace MIPStar.Connes.Crown

open ConnesSeven ConnesRound ConnesALT ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {d : ℕ} {x y z v w : UnitaryMatrix d} {α β : ℝ}

/-- The two squared-norm conventions agree even on the empty matrix. -/
theorem hs_sq (X : M d) : hsNorm X ^ 2 = q X := by
  rw [hsNorm_sq, q, Microstate.tr, trace_gram_re, Fintype.card_fin]

/-- Triangle inequality in subtractive form. -/
theorem triangle (X Y Z : CMatrix d) :
    hsNorm (X-Z) ≤ hsNorm (X-Y) + hsNorm (Y-Z) := by
  simpa only [sub_add_sub_cancel] using hsNorm_add_le (X-Y) (Y-Z)

/-- A dimension-free group tolerance. -/
def Near (α : ℝ) (x y : UnitaryMatrix d) : Prop := unitaryDist x y ≤ α

namespace Near

theorem sq (h : Near α x y) : q (x.val-y.val) ≤ α^2 := by
  rw [← hs_sq]
  exact pow_le_pow_left₀ (unitaryDist_nonneg _ _) h 2

theorem of_sq (a : 0 ≤ α) (h : q (x.val-y.val) ≤ α^2) : Near α x y := by
  rw [← hs_sq] at h
  exact (sq_le_sq₀ (hsNorm_nonneg _) a).mp h

theorem pos (h : Near α x y) : 0 ≤ α := (unitaryDist_nonneg _ _).trans h

theorem mono (h : Near α x y) (e : α ≤ β) : Near β x y := le_trans h e

theorem symm (h : Near α x y) : Near α y x := by
  rwa [Near, unitaryDist_comm, ← Near]

theorem refl (x : UnitaryMatrix d) : Near 0 x x := by rw [Near, unitaryDist_self]

theorem trans (h : Near α x y) (k : Near β y z) : Near (α+β) x z :=
  (unitaryDist_triangle _ y _).trans (add_le_add h k)

theorem left (h : Near α x y) (z : UnitaryMatrix d) : Near α (z*x) (z*y) := by
  rwa [Near, unitaryDist_mul_left, ← Near]

theorem right (h : Near α x y) (z : UnitaryMatrix d) : Near α (x*z) (y*z) := by
  rwa [Near, unitaryDist_mul_right, ← Near]

theorem mul (h : Near α x y) (k : Near β v w) : Near (α+β) (x*v) (y*w) :=
  (h.right v).trans (k.left y)

theorem inv (h : Near α x y) : Near α x⁻¹ y⁻¹ := by
  have g := (h.symm.left y⁻¹).right x⁻¹
  simpa only [inv_mul_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one] using g

theorem pow (h : Near α x y) (n : ℕ) : Near (n*α) (x^n) (y^n) := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact refl _
  | succ n ih =>
    rw [pow_succ, pow_succ y, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem conj (h : Near α x y) (z : UnitaryMatrix d) : Near α (ad z x) (ad z y) :=
  (h.left z).right z⁻¹

theorem act (h : Near α x y) (k : Near β v w) :
    Near (α+β+α) (ad x v) (ad y w) := (h.mul k).mul h.inv

theorem comm (h : Near α x y) (k : Near β v w) :
    Near (2*(α+β)) (ck x v) (ck y w) := by
  rw [ck, ck, two_mul, add_comm α β] -- use a separate arithmetic coercion below
  exact ((h.mul k).mul (k.mul h).inv).mono (by linarith)

theorem ck_one : Near α (ck x y) 1 ↔ Near α (x*y) (y*x) := by
  rw [Near, Near, unitaryDist_eq_length (x*y), ck]
  rfl

theorem ad_self : Near α (ad x y) y ↔ Near α (x*y) (y*x) := by
  rw [Near, Near, ← unitaryDist_mul_right (ad x y) y x, ad, mul_assoc (x*y),
    inv_mul_cancel, mul_one]

theorem swap : Near α (ck x y) 1 → Near α (ck y x) 1 :=
  fun h => ck_one.mpr (ck_one.mp h).symm

theorem conjugate_ck (h : Near α (ck x y) v) (z : UnitaryMatrix d) :
    Near α (ck (ad z x) (ad z y)) (ad z v) := by
  rw [show ck (ad z x) (ad z y) = ad z (ck x y) by unfold ck ad; group]
  exact h.conj z

theorem conjugate_one (h : Near α (ck x y) 1) (z : UnitaryMatrix d) :
    Near α (ck (ad z x) (ad z y)) 1 := by
  simpa only [show ad z (1 : UnitaryMatrix d) = 1 by rw [ad, mul_one, mul_inv_cancel]]
    using h.conjugate_ck z

theorem one_of_mul_inv : Near α (x*y⁻¹) 1 ↔ Near α x y := by
  rw [Near, Near, unitaryDist_eq_length x y]
  rfl

theorem ad_inv : Near α (ad x y) z ↔ Near α y (ad x⁻¹ z) := by
  have fix (u v : UnitaryMatrix d) : ad u⁻¹ (ad u v) = v := by unfold ad; group
  constructor
  · intro h
    exact (fix x y) ▸ h.conj x⁻¹
  · intro h
    have g := h.conj x
    rwa [show ad x (ad x⁻¹ z) = z by unfold ad; group] at g

end Near

#print axioms hs_sq
#print axioms Near.comm
#print axioms Near.conjugate_one

end
end MIPStar.Connes.Crown

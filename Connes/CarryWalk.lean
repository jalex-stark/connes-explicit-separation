module

public import Connes.CarryShift

@[expose] public section
/-! Summing signed slides on the shorter arc of the 19-cycle. -/
namespace MIPStar.Connes.Carry
open Crown Crown.Grid ConnesSeven ThomGame.Analysis FiveSharp Accel
open Skew (account spread)
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {θ : ℝ} (p : Section D θ x y)
include p

/-- Potential changes cancel even in the weighted norm. -/
theorem walk (n : ℕ) (i j k : F) :
    WeightedNear D ((118000*n+1460*account j k-1460*account j (k-n*j))*θ)
      (section19 x y i j k*x^n) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (26100*n*θ) (section19 x y i j k*y^n) (section19 x y i (j+n) k) := by
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero,zero_add,
      sub_self]
    exact ⟨.refl _ _,.refl _ _⟩
  | succ n ih =>
    have m := (ih.1.right x).trans (shift p (i+n) j (k-n*j))
    have w := (ih.2.right y).trans (p.shift_y i (j+n) k)
    simp only [pow_succ, ← mul_assoc (section19 x y i j k), Nat.cast_succ, add_mul,
      one_mul, ← add_assoc, ← sub_sub]
    exact ⟨m.mono (by linarith only [p.dx,p.pos]),w.mono (by linarith only [p.dy,p.pos])⟩

/-- At most nine steps and one bounded potential difference. -/
theorem short (n : F) (hn : n.val ≤ 9) (i j k : F) :
    WeightedNear D (1352000*θ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (1352000*θ) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  have h := walk p n.val i j k
  rw [ZMod.natCast_zmod_val] at h
  have u : (n.val : ℝ) ≤ 9 := by exact_mod_cast hn
  exact ⟨h.1.mono (mul_le_mul_of_nonneg_right
    (by linarith only [u,spread j k (k-n*j)]) p.pos),
    h.2.mono (mul_le_mul_of_nonneg_right (by linarith only [u]) p.pos)⟩

/-- Long powers are recovered from the complementary short powers. -/
theorem powers (n i j k : F) :
    WeightedNear D (1353000*θ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (1353000*θ) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have h := short p n hn i j k
    exact ⟨h.1.mono (by linarith only [p.pos]),h.2.mono (by linarith only [p.pos])⟩
  have v : (-n).val ≤ 9 := by rw [ZMod.neg_val]; split <;> omega
  have a := (short p (-n) v (i+n) j (k-n*j)).1.symm.right (x^(-n).val)⁻¹
  have b := (short p (-n) v i (j+n) k).2.symm.right (y^(-n).val)⁻¹
  rw [add_neg_cancel_right, neg_mul, sub_neg_eq_add, sub_add_cancel, mul_inv_cancel_right,
    disp_inv] at a
  rw [add_neg_cancel_right, mul_inv_cancel_right, disp_inv] at b
  exact ⟨(((complement p.ox n).left _).trans a).mono
      (by linarith only [disp_digit p.dx (-n),p.pos]),
    (((complement p.oy n).left _).trans b).mono
      (by linarith only [disp_digit p.dy (-n),p.pos])⟩

/-- The right suffix in reversing a comparison costs at most 252 units. -/
theorem inverse (n i j k : F) :
    WeightedNear D (1354000*θ) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (1354000*θ) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have a := (powers p n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (powers p n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  exact ⟨a.mono (by linarith only [p.pos, disp_digit p.dx n]),
    b.mono (by linarith only [p.pos, disp_digit p.dy n])⟩

#print axioms powers
#print axioms inverse
end MIPStar.Connes.Carry

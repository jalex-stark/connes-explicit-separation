module

public import Connes.SkewDigit

@[expose] public section
/-! SKEW §3. The intermediate account cancels exactly. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ConnesSeven ThomGame.Analysis Residue
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ} (p : Clean δ x y)
include p

theorem walk (n : ℕ) (i j k : F) :
    Near ((99*n+account j k-account j (k-n*j))*δ)
      (section19 x y i j k*x^n) (section19 x y (i+n) j (k-n*j)) ∧
    Near (37*n*δ) (section19 x y i j k*y^n) (section19 x y i (j+n) k) := by
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero,zero_add,
      sub_self]
    exact ⟨.refl _,.refl _⟩
  | succ n ih =>
    have h := shift_x p (i+n) j (k-n*j)
    have g := shift_y p i (j+n) k
    have m := (ih.1.right x).trans h
    have w := (ih.2.right y).trans g
    simp only [pow_succ, ← mul_assoc (section19 x y i j k), Nat.cast_succ, add_mul,
      one_mul, ← add_assoc, ← sub_sub]
    exact ⟨m.mono (le_of_eq (by ring)),w.mono (le_of_eq (by ring))⟩

theorem short (n : F) (hn : n.val ≤ 9) (i j k : F) :
    Near (1089*δ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
      Near (333*δ) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  have h := walk p n.val i j k
  rw [ZMod.natCast_zmod_val] at h
  have u : (n.val : ℝ) ≤ 9 := by exact_mod_cast hn
  exact ⟨h.1.mono (mul_le_mul_of_nonneg_right
    (by linarith only [u,spread j k (k-n*j)]) p.ox.pos),
    h.2.mono (mul_le_mul_of_nonneg_right (by linarith only [u]) p.ox.pos)⟩

theorem powers (n i j k : F) :
    Near (1090*δ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
      Near (334*δ) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have h := short p n hn i j k
    exact ⟨h.1.mono (by linarith only [p.ox.pos]),h.2.mono (by linarith only [p.ox.pos])⟩
  have v : (-n).val ≤ 9 := by rw [ZMod.neg_val]; split <;> omega
  have a := (short p (-n) v (i+n) j (k-n*j)).1.symm.right (x^(-n).val)⁻¹
  have b := (short p (-n) v i (j+n) k).2.symm.right (y^(-n).val)⁻¹
  rw [add_neg_cancel_right, neg_mul, sub_neg_eq_add, sub_add_cancel, mul_inv_cancel_right] at a
  rw [add_neg_cancel_right, mul_inv_cancel_right] at b
  exact ⟨(((complement p.ox n).left _).trans a).mono (by linarith),
    (((complement p.oy n).left _).trans b).mono (by linarith)⟩

#print axioms short
#print axioms powers
end MIPStar.Connes.Skew

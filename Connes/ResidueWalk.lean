module

public import Connes.ResidueDigit

@[expose] public section
/-! RESIDUE §2. Choose the short direction on the 19-cycle. -/
namespace MIPStar.Connes.Residue.Clean
open Crown Crown.Grid ConnesSeven ThomGame.Analysis

variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ} (p : Clean δ x y)
include p

private theorem shift (n : ℕ) (i j k : F) :
    Near (n*(228*δ)) (section19 x y i j k * x^n)
      (section19 x y (i+n) j (k-n*j)) ∧
    Near (n*(228*δ)) (section19 x y i j k * y^n)
      (section19 x y i (j+n) k) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero, sub_zero]
    exact ⟨.refl _,.refl _⟩
  | succ n ih =>
    have h := p.shift_x (i+n) j (k-n*j)
    have g := p.shift_y i (j+n) k
    have m := (ih.1.right x).trans h
    have w := (ih.2.right y).trans g
    simp only [pow_succ, ← mul_assoc (section19 x y i j k), Nat.cast_succ, add_mul,
      one_mul, ← add_assoc, ← sub_sub]
    exact ⟨m,w⟩

private theorem short (n : F) (hn : n.val ≤ 9) (i j k : F) :
    Near (2052*δ) (section19 x y i j k * x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
      Near (2052*δ) (section19 x y i j k * y^n.val)
        (section19 x y i (j+n) k) := by
  have h := p.shift n.val i j k
  rw [ZMod.natCast_zmod_val] at h
  have u : (n.val : ℝ) ≤ 9 := by exact_mod_cast hn
  have l : n.val*(228*δ) ≤ 2052*δ := by
    linarith only [mul_le_mul_of_nonneg_right u p.ox.pos]
  exact ⟨h.1.mono l,h.2.mono l⟩

theorem powers (n i j k : F) :
    Near (2053*δ) (section19 x y i j k * x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
      Near (2053*δ) (section19 x y i j k * y^n.val)
        (section19 x y i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have h := p.short n hn i j k
    have l : 2052*δ ≤ 2053*δ := by linarith only [p.ox.pos]
    exact ⟨h.1.mono l,h.2.mono l⟩
  have v : (-n).val ≤ 9 := by rw [ZMod.neg_val]; split <;> omega
  have a := (p.short (-n) v (i+n) j (k-n*j)).1.symm.right (x^(-n).val)⁻¹
  have b := (p.short (-n) v i (j+n) k).2.symm.right (y^(-n).val)⁻¹
  rw [add_neg_cancel_right, neg_mul, sub_neg_eq_add, sub_add_cancel, mul_inv_cancel_right] at a
  rw [add_neg_cancel_right, mul_inv_cancel_right] at b
  have l : δ+2052*δ ≤ 2053*δ := by linarith
  exact ⟨(((complement p.ox n).left _).trans a).mono l,
    (((complement p.oy n).left _).trans b).mono l⟩

#print axioms powers
end MIPStar.Connes.Residue.Clean

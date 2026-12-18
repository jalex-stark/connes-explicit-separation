module

public import Connes.CrownHeis

@[expose] public section
/-! FINITE2 §2. Transport of all 19 powers, in both directions. -/

namespace MIPStar.Connes.Crown.Grid

open ConnesSeven ThomGame.Analysis

noncomputable section
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

/-- Only the two order relations and the centralities inside this pair are used. -/
structure Local (δ : ℝ) (x y : UnitaryMatrix d) : Prop extends Pair δ x y where
  ox : Near δ (x^19) 1
  oy : Near δ (y^19) 1

namespace Local

variable (p : Local δ x y)
include p

private theorem shift (n : ℕ) (i j k : F) :
    Near (n*(1024*δ)) (section19 x y i j k * x^n)
      (section19 x y (i+n) j (k-n*j)) ∧
    Near (n*(1024*δ)) (section19 x y i j k * y^n)
      (section19 x y i (j+n) k) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero, sub_zero]
    exact ⟨.refl _,.refl _⟩
  | succ n ih =>
    have h := shift_x p.toPair p.ox p.oy (i+n) j (k-n*j)
    have g := shift_y p.toPair p.oy i (j+n) k
    have m := (ih.1.right x).trans h
    have w := (ih.2.right y).trans (g.mono (show 20*δ ≤ 1024*δ by linarith [p.ox.pos]))
    simp only [pow_succ, ← mul_assoc (section19 x y i j k), Nat.cast_succ, add_mul,
      one_mul, ← add_assoc, ← sub_sub]
    exact ⟨m,w⟩

theorem powers (n i j k : F) :
    Near (20480*δ) (section19 x y i j k * x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
      Near (20480*δ) (section19 x y i j k * y^n.val)
        (section19 x y i (j+n) k) := by
  have h := p.shift n.val i j k
  rw [ZMod.natCast_zmod_val] at h
  have u : (n.val : ℝ) ≤ 18 := by
    have e := n.val_lt
    exact_mod_cast (show n.val ≤ 18 by omega)
  have l : n.val*(1024*δ) ≤ 20480*δ := by nlinarith [p.ox.pos]
  exact ⟨h.1.mono l,h.2.mono l⟩

theorem inverse_powers (n i j k : F) :
    Near (20480*δ) (section19 x y i j k * (x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
      Near (20480*δ) (section19 x y i j k * (y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have a := (p.powers n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (p.powers n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right] at a
  rw [sub_add_cancel, mul_inv_cancel_right] at b
  exact ⟨a,b⟩

end Local

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem P_shift (f : Array19 E) (i j k : F) :
    avg (fun n => f (i+n) j (k-n*j)) = P f i j k := by
  rw [P_eval, ← avg_equiv (Equiv.addLeft i) (fun l => f l j (k+(i-l)*j))]
  apply avg_congr
  intro n
  change _ = f (i+n) j _
  congr 1
  change k-n*j = k+(i-(i+n))*j
  ring

theorem P_inv (f : Array19 E) (i j k : F) :
    avg (fun n => f (i-n) j (k+n*j)) = P f i j k := by
  rw [← P_shift, ← avg_equiv (Equiv.neg F) (fun n => f (i+n) j (k-n*j))]
  simp [sub_eq_add_neg]

theorem Q_shift (f : Array19 E) (i j k : F) :
    avg (fun n => f i (j+n) k) = Q f i j k := by
  rw [Q_eval]
  exact avg_equiv (Equiv.addLeft j) (fun l => f i l k)

theorem Q_inv (f : Array19 E) (i j k : F) :
    avg (fun n => f i (j-n) k) = Q f i j k := by
  rw [← Q_shift, ← avg_equiv (Equiv.neg F) (fun n => f i (j+n) k)]
  simp [sub_eq_add_neg]

#print axioms Local.powers
#print axioms Local.inverse_powers
#print axioms P_shift

end
end MIPStar.Connes.Crown.Grid

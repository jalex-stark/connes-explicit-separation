import Connes.Phase3Obstruction.AngleMean

/-! On an ordered pair with both centrality laws at precision δ, use
the smaller pass cost and keep the quadratic remainder of SkewFare.
The potential still telescopes under powers, as in SkewWalk. -/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue
open Skew (account fare slides)
noncomputable section
set_option maxHeartbeats 730000
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

def rate (j : F) := (81:ℝ) - 13/20*((j.val:ℝ)-19/2)^2

theorem positiveDigit (j k : F) (h : j.val ≤ k.val) :
    fare j.val ≤ rate j - 19 + account j k - account j (k-j) := by
  unfold fare account rate
  rw [ZMod.val_sub h,Nat.cast_sub h]
  linarith only [sq_nonneg ((j.val:ℝ)-19/2)]

theorem negativeDigit (j k : F) (h : k.val < j.val) :
    fare (-j).val + 2 ≤ rate j - 19 + account j k - account j (k-j) := by
  have u := j.val_lt
  have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
  have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val,if_neg nz]
  have eq : (k-j).val = (-j).val + k.val := by
    rw [sub_eq_add_neg,add_comm k,ZMod.val_add_of_lt (by omega)]
  unfold fare account rate
  rw [eq,neg,Nat.cast_add,Nat.cast_sub (show j.val ≤ 19 by omega),Nat.cast_ofNat]
  linarith only [sq_nonneg ((j.val:ℝ)-19/2)]

variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ} (p : Clean δ x y)
include p

theorem digit (j k : F) :
    Near ((rate j - 19+account j k-account j (k-j))*δ)
      (y^j.val*x*ck x y^k.val) (x*y^j.val*ck x y^(k-j).val) := by
  have hd := p.ox.pos
  have hj := j.val_lt
  rcases le_or_gt j.val k.val with h | h
  · have eq : j.val + (k-j).val = k.val := by rw [ZMod.val_sub h]; omega
    have t := (slides p j.val).1.symm.right (ck x y^(k-j).val)
    rw [mul_assoc, ← pow_add, eq] at t
    exact t.mono (mul_le_mul_of_nonneg_right (by linarith only [positiveDigit j k h]) hd)
  · have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
    have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val, if_neg nz]
    have eq : (k-j).val = (-j).val + k.val := by
      rw [sub_eq_add_neg,add_comm k, ZMod.val_add_of_lt (by omega)]
    have a := complement p.oy j
    rw [← inv_pow] at a
    have s := (slides p (-j).val).2.symm.right (ck x y^(k-j).val)
    rw [mul_assoc, inv_pow (ck x y), eq, pow_add, inv_mul_cancel_left] at s
    rw [eq,pow_add]
    have m := ((a.right x).right (ck x y^k.val)).trans s
    apply (m.trans ((a.symm.left x).right _)).mono
    linarith only [mul_le_mul_of_nonneg_right (negativeDigit j k h) hd]

variable (u : Pair δ x y)
include u

theorem shift_x (i j k : F) :
    Near ((rate j+account j k-account j (k-j))*δ)
      (section19 x y i j k*x) (section19 x y (i+1) j (k-j)) := by
  have e := (u.first.pass k.val).left (x^i.val*y^j.val)
  simp only [← mul_assoc] at e
  have t := (digit p j k).left (x^i.val)
  simp only [← mul_assoc] at t
  have w := ((p.ox.add_one i).right (y^j.val)).right (ck x y^(k-j).val)
  unfold section19
  apply ((e.trans t).trans w).mono
  linarith only [mul_le_mul_of_nonneg_right (val_bound k) p.ox.pos]

theorem shift_y (i j k : F) :
    Near (19*δ) (section19 x y i j k*y) (section19 x y i (j+1) k) := by
  have e := (u.second.pass k.val).left (x^i.val*y^j.val)
  rw [← mul_assoc (x^i.val*y^j.val), ← mul_assoc (x^i.val*y^j.val),
    mul_assoc (x^i.val) (y^j.val) y] at e
  have t := ((p.oy.add_one j).left (x^i.val)).right (ck x y ^ k.val)
  apply (e.trans t).mono
  linarith only [mul_le_mul_of_nonneg_right (val_bound k) p.ox.pos]

theorem walk (n : ℕ) (i j k : F) :
    Near ((rate j*n+account j k-account j (k-n*j))*δ)
      (section19 x y i j k*x^n) (section19 x y (i+n) j (k-n*j)) ∧
    Near (19*n*δ) (section19 x y i j k*y^n) (section19 x y i (j+n) k) := by
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero,zero_add,
      sub_self]
    exact ⟨.refl _,.refl _⟩
  | succ n ih =>
    have h := shift_x p u (i+n) j (k-n*j)
    have g := shift_y p u i (j+n) k
    have m := (ih.1.right x).trans h
    have w := (ih.2.right y).trans g
    simp only [pow_succ, ← mul_assoc (section19 x y i j k), Nat.cast_succ, add_mul,
      one_mul, ← add_assoc, ← sub_sub]
    exact ⟨m.mono (le_of_eq (by ring)),w.mono (le_of_eq (by ring))⟩

#print axioms walk
end
end MIPStar.Connes.Phase3Obstruction.Oriented

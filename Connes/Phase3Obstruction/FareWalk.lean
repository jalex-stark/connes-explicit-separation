import Connes.Phase3Obstruction.FareFlat

/-! The signed slides of CarryShift and CarryWalk for the two base orientations. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open Carry (complement)
set_option maxHeartbeats 760000
open Crown Crown.Grid ConnesSeven AltPort FiveSharp Accel
open Skew (fare account spread straight carry)
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {θ : ℝ}

open Model (Section backwards delta)
noncomputable def roll (j : F) := 254*Oriented.rate j + 876

variable (p : Model.Section D θ x y)
include p

/-- The signed slide has a telescoping central-digit potential. -/
theorem digit (j k : F) :
    WeightedNear D (((254*Oriented.rate j-3864) + 254*account j k - 254*account j (k-j))*θ)
      (y^j.val*x*ck x y^k.val) (x*y^j.val*ck x y^(k-j).val) := by
  have hj := j.val_lt
  rcases le_or_gt j.val k.val with h | h
  · have eq : j.val + (k-j).val = k.val := by rw [ZMod.val_sub h]; omega
    have t := (p.shuffle j.val).symm.right (ck x y^(k-j).val)
    rw [mul_assoc, ← pow_add, eq] at t
    apply t.mono
    have a  := Oriented.positiveDigit j k h
    unfold fare at a
    linarith only [mul_le_mul_of_nonneg_right a p.pos,p.dc_digit (k-j),p.pos,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) p.pos,
      mul_nonneg (sq_nonneg (j.val:ℝ)) p.pos]
  · have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
    have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val, if_neg nz]
    have eq : (k-j).val = (-j).val + k.val := by
      rw [sub_eq_add_neg,add_comm k, ZMod.val_add_of_lt (by omega)]
    have a := complement p.oy j
    rw [← inv_pow] at a
    have s := (backwards p (-j).val).symm.right (ck x y^(k-j).val)
    rw [mul_assoc ((y⁻¹)^(-j).val*x), inv_pow (ck x y), eq, pow_add, inv_mul_cancel_left] at s
    rw [eq,pow_add]
    have m := ((a.right x).right (ck x y^k.val)).trans s
    apply (m.trans ((a.symm.left x).right _)).mono
    rw [← pow_add, ← eq]
    linarith only [mul_le_mul_of_nonneg_right (Oriented.negativeDigit j k h) p.pos,p.dx,
      p.dc_digit k,p.dc_digit (k-j),p.pos]

/-- One weighted step with a potential difference and uniform suffix charge. -/
theorem shift (i j k : F) :
    WeightedNear D (((254*Oriented.rate j+828) + 254*account j k - 254*account j (k-j))*θ)
      (section19 x y i j k*x) (section19 x y (i+1) j (k-j)) := by
  have e := (Model.Section.pass p.first_swap p.dc k.val).left (x^i.val*y^j.val)
  simp only [← mul_assoc] at e
  have t := (digit p j k).left (x^i.val)
  simp only [← mul_assoc] at t
  have w := ((p.ox.add_one i).right (y^j.val)).right (ck x y^(k-j).val)
  unfold section19
  apply ((e.trans t).trans w).mono
  linarith only [mul_le_mul_of_nonneg_right (Residue.val_bound k) p.pos,
    p.dc_digit (k-j), disp_digit p.dy j, p.pos]

theorem walk (n : ℕ) (i j k : F) :
    WeightedNear D ((roll j*n+254*account j k-254*account j (k-n*j))*θ)
      (section19 x y i j k*x^n) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (4590*n*θ) (section19 x y i j k*y^n) (section19 x y i (j+n) k) := by
  unfold roll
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

#print axioms walk
end MIPStar.Connes.Phase3Obstruction.Fare

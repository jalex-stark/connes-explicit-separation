import Connes.Phase3Obstruction.ModelSection

/-! The signed slides of CarryShift and CarryWalk for the two base orientations. -/
namespace MIPStar.Connes.Phase3Obstruction.Model
open Carry (complement)
set_option maxHeartbeats 760000
open Crown Crown.Grid ConnesSeven AltPort FiveSharp Accel
open Skew (fare account spread straight carry)
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {θ : ℝ}

variable (p : Section D θ x y)
include p

/-- A negative slide pays the displacement of the inverted commutation test once. -/
theorem backwards (n : ℕ) :
    WeightedNear D (254*fare n*θ) (x*(y⁻¹)^n)
      ((y⁻¹)^n*x*((ck x y)⁻¹)^n) := by
  let c := ck x y
  have base : WeightedNear D (222*θ) (x*y⁻¹) (y⁻¹*x*c⁻¹) := by
    have e := (p.first_swap.left c⁻¹).right c⁻¹
    rw [inv_mul_cancel_left, mul_assoc, mul_inv_cancel_right] at e
    unfold c at e
    have v := e.symm.left y⁻¹
    rw [show y⁻¹*((ck x y)⁻¹*x) = x*y⁻¹ by unfold ck; group, ← mul_assoc y⁻¹ x] at v
    apply v.mono
    rw [disp_inv]
    linarith only [p.dc,p.pos]
  have slide (j : ℕ) :
      WeightedNear D ((127*(j:ℝ)^2+107*j)*θ) (x*(y⁻¹)^j)
        ((y⁻¹)^j*x*(c⁻¹)^j) := by
    induction j with
    | zero =>
      simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero, mul_zero, zero_mul]
      exact .refl _ _
    | succ j ih =>
      have b := (Section.pass p.second_swap p.dc j).inv.symm
      rw [mul_inv_rev, mul_inv_rev, ← inv_pow] at b
      have k := b.left ((y⁻¹)^j*x)
      rw [← mul_assoc, ← mul_assoc] at k
      have t := (ih.right y⁻¹).trans k
      have m := (base.left ((y⁻¹)^j)).right ((c⁻¹)^j)
      rw [← mul_assoc ((y⁻¹)^j) x, ← mul_assoc ((y⁻¹)^j) (y⁻¹*x),
        ← mul_assoc ((y⁻¹)^j) y⁻¹, ← pow_succ, mul_assoc ((y⁻¹)^(j+1)*x), ← pow_succ'] at m
      have v := t.trans m
      rw [mul_assoc x, ← pow_succ] at v
      apply v.mono
      rw [Nat.cast_succ, disp_inv, inv_pow, disp_inv]
      unfold c
      linarith only [disp_mul (ck x y ^ j) y D, p.dy, p.dc_pow j, p.pos,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) p.pos]
  apply (slide n).mono
  unfold fare
  linarith only [p.pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p.pos]

/-- The signed slide has a telescoping central-digit potential. -/
theorem digit (j k : F) :
    WeightedNear D ((16710 + 254*account j k - 254*account j (k-j))*θ)
      (y^j.val*x*ck x y^k.val) (x*y^j.val*ck x y^(k-j).val) := by
  have hj := j.val_lt
  rcases le_or_gt j.val k.val with h | h
  · have eq : j.val + (k-j).val = k.val := by rw [ZMod.val_sub h]; omega
    have t := (p.shuffle j.val).symm.right (ck x y^(k-j).val)
    rw [mul_assoc, ← pow_add, eq] at t
    apply t.mono
    have a := straight j k h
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
    linarith only [mul_le_mul_of_nonneg_right (carry j k h) p.pos,p.dx,
      p.dc_digit k,p.dc_digit (k-j),p.pos]

/-- One weighted step with a potential difference and uniform suffix charge. -/
theorem shift (i j k : F) :
    WeightedNear D ((21402 + 254*account j k - 254*account j (k-j))*θ)
      (section19 x y i j k*x) (section19 x y (i+1) j (k-j)) := by
  have e := (Section.pass p.first_swap p.dc k.val).left (x^i.val*y^j.val)
  simp only [← mul_assoc] at e
  have t := (digit p j k).left (x^i.val)
  simp only [← mul_assoc] at t
  have w := ((p.ox.add_one i).right (y^j.val)).right (ck x y^(k-j).val)
  unfold section19
  apply ((e.trans t).trans w).mono
  linarith only [mul_le_mul_of_nonneg_right (Residue.val_bound k) p.pos,
    p.dc_digit (k-j), disp_digit p.dy j, p.pos]

theorem walk (n : ℕ) (i j k : F) :
    WeightedNear D ((21450*n+254*account j k-254*account j (k-n*j))*θ)
      (section19 x y i j k*x^n) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (4590*n*θ) (section19 x y i j k*y^n) (section19 x y i (j+n) k) := by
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
end MIPStar.Connes.Phase3Obstruction.Model

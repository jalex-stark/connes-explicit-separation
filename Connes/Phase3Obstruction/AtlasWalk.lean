import Connes.Phase3Obstruction.AtlasSection

/-! An affine potential in the central digit. Its coefficient is the
difference of the two slide prices divided by 19. Consequently the
amortized charge is the exact weighted average of their bounds. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

def slide (a b v h o : ℝ) (j : F) :=
  (j.val:ℝ)*(19-j.val)*(bend b h/2+2*step a v h/19) + 2*j.val*o/19

def slope (a b v h o : ℝ) (j : F) :=
  ((j.val:ℝ)-9)*bend b h + (2*j.val-19)*step a v h/19 - 2*o/19

def bank (a b v h o : ℝ) (j k : F) := slope a b v h o j*k.val

theorem pricePos (j k : F) (hj : j.val ≤ k.val) :
    bend b h*(j.val:ℝ)*(j.val+1)/2+step a v h*j.val =
      slide a b v h o j+bank a b v h o j k-bank a b v h o j (k-j) := by
  unfold slide bank slope
  rw [ZMod.val_sub hj,Nat.cast_sub hj]
  ring

theorem priceNeg (j k : F) (hj : k.val < j.val) :
    bend b h*((-j).val:ℝ)*((-j).val-1)/2+step a v h*(-j).val+2*o =
      slide a b v h o j+bank a b v h o j k-bank a b v h o j (k-j) := by
  have u := j.val_lt
  have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
  have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val,if_neg nz]
  have eq : (k-j).val = (-j).val + k.val := by
    rw [sub_eq_add_neg,add_comm k,ZMod.val_add_of_lt (by omega)]
  unfold slide bank slope
  rw [eq,neg,Nat.cast_add,Nat.cast_sub (show j.val ≤ 19 by omega),Nat.cast_ofNat]
  ring

def roll (a b v h o : ℝ) (j : F) := slide a b v h o j + 18*a+180*h+40*v+o
def axis (b v h o : ℝ) := 18*b+72*h+o+2*v

theorem complement (u : WeightedNear D o (x^19) 1) (i : F) :
    WeightedNear D o (x^i.val) (x^(-i).val)⁻¹ := by
  have m := (u.add_exponents (-i) i).left (x^(-i).val)⁻¹
  simpa only [neg_add_cancel,ZMod.val_zero,pow_zero,inv_mul_cancel_left,mul_one] using m

namespace Section
variable (p : Section D x y a b v h o)
include p

theorem digit (j k : F) :
    WeightedNear D (slide a b v h o j + bank a b v h o j k - bank a b v h o j (k-j)+2*v+108*h)
      (y^j.val*x*ck x y^k.val) (x*y^j.val*ck x y^(k-j).val) := by
  have hj := j.val_lt
  rcases le_or_gt j.val k.val with e | e
  · have eq : j.val + (k-j).val = k.val := by rw [ZMod.val_sub e]; omega
    have t := (p.shuffle j.val).symm.right (ck x y^(k-j).val)
    rw [mul_assoc (y^j.val*x), ← pow_add, eq] at t
    apply t.mono
    linarith only [pricePos (a:=a) (b:=b) (v:=v) (h:=h) (o:=o) j k e,
      p.dc_digit (k-j),p.hh,p.hv]
  · have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
    have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val, if_neg nz]
    have eq : (k-j).val = (-j).val + k.val := by
      rw [sub_eq_add_neg,add_comm k, ZMod.val_add_of_lt (by omega)]
    have w := complement p.oy j
    rw [← inv_pow] at w
    have s := (p.backwards (-j).val).symm.right (ck x y^(k-j).val)
    rw [mul_assoc ((y⁻¹)^(-j).val*x), inv_pow (ck x y), eq, pow_add, inv_mul_cancel_left] at s
    rw [eq,pow_add]
    have m := ((w.right x).right (ck x y^k.val)).trans s
    apply (m.trans ((w.symm.left x).right _)).mono
    rw [← pow_add, ← eq]
    linarith only [priceNeg (a:=a) (b:=b) (v:=v) (h:=h) (o:=o) j k e,p.dx,
      p.dc_digit k,p.dc_digit (k-j)]

theorem shift (i j k : F) :
    WeightedNear D (roll a b v h o j - 2*v + bank a b v h o j k - bank a b v h o j (k-j))
      (section19 x y i j k*x) (section19 x y (i+1) j (k-j)) := by
  have e := (pass p.first p.dc k.val).left (x^i.val*y^j.val)
  simp only [← mul_assoc] at e
  have t := (digit p j k).left (x^i.val)
  simp only [← mul_assoc] at t
  have w := ((p.ox.add_one i).right (y^j.val)).right (ck x y^(k-j).val)
  unfold section19
  apply ((e.trans t).trans w).mono
  unfold roll
  linarith only [mul_le_mul_of_nonneg_right (Residue.val_bound k)
    (add_nonneg p.first.pos (show 0 ≤ 2*h by linarith only [p.hh])),p.dc_digit (k-j),disp_digit p.dy j]

theorem walk (n : ℕ) (i j k : F) :
    WeightedNear D (roll a b v h o j*n+bank a b v h o j k-bank a b v h o j (k-n*j))
      (section19 x y i j k*x^n) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (axis b v h o*n) (section19 x y i j k*y^n) (section19 x y i (j+n) k) := by
  unfold axis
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
    exact ⟨m.mono (by linarith only [p.dx]),w.mono (by linarith only [p.dy])⟩

#print axioms walk
end Section
end
end MIPStar.Connes.Phase3Obstruction.Atlas

import Connes.Phase3Obstruction.DawnShuffle

/-! The horizontal slide has the same mean as in CompassDigit and the opposite choice of diagonal in the two triangular costs. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open Atlas (Section Replica complement)
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}


def slide (b v h o : ℝ) (j : F) :=
  (j.val:ℝ)*(19-j.val)*(bend b v h/2+2*step v/19) + 2*j.val*o/19

def slope (b v h o : ℝ) (j : F) :=
  ((j.val:ℝ)-10)*bend b v h + (2*j.val-19)*step v/19 - 2*o/19

def bank (b v h o : ℝ) (j k : F) := slope b v h o j*k.val

theorem pricePos (j k : F) (hj : j.val ≤ k.val) :
    bend b v h*(j.val:ℝ)*(j.val-1)/2+step v*j.val =
      slide b v h o j+bank b v h o j k-bank b v h o j (k-j) := by
  unfold slide bank slope
  rw [ZMod.val_sub hj,Nat.cast_sub hj]
  ring

theorem priceNeg (j k : F) (hj : k.val < j.val) :
    bend b v h*((-j).val:ℝ)*((-j).val+1)/2+step v*(-j).val+2*o =
      slide b v h o j+bank b v h o j k-bank b v h o j (k-j) := by
  have u := j.val_lt
  have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
  have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val,if_neg nz]
  have eq : (k-j).val = (-j).val + k.val := by
    rw [sub_eq_add_neg,add_comm k,ZMod.val_add_of_lt (by omega)]
  unfold slide bank slope
  rw [eq,neg,Nat.cast_add,Nat.cast_sub (show j.val ≤ 19 by omega),Nat.cast_ofNat]
  ring

def roll (a b v h o : ℝ) (j : F) := slide b v h o j + 9*a+72*h+80*v+o
open Compass (center)
variable (p : Section D x y a b v h o)
include p

theorem digit (j k : F) :
    WeightedNear D (slide b v h o j + bank b v h o j k - bank b v h o j (k-j)+
      a*(k-j).val+36*h+38*v)
      (ck x y^k.val*y^j.val*x) (x*ck x y^(k-j).val*y^j.val) := by
  have hj := j.val_lt
  have t := (Section.pass p.first p.dc (k-j).val).right (y^j.val)
  have u := mul_le_mul_of_nonneg_right (Residue.val_bound (k-j)) p.hh
  rcases le_or_gt j.val k.val with e | e
  · have eq : (k-j).val + j.val = k.val := by rw [ZMod.val_sub e]; omega
    have m := (shuffle p j.val).symm.left (ck x y^(k-j).val)
    rw [←mul_assoc,←mul_assoc,←pow_add,eq,←mul_assoc] at m
    apply (m.trans t).mono
    linarith only [pricePos (b:=b) (v:=v) (h:=h) (o:=o) j k e,
      p.hv,disp_digit p.dy j,u]
  · have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
    have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val, if_neg nz]
    have eq : (k-j).val = k.val + (-j).val := by
      rw [sub_eq_add_neg,ZMod.val_add_of_lt (by omega)]
    have w := complement p.oy j
    rw [← inv_pow] at w
    have z := (backwards p (-j).val).symm.left (ck x y^(k-j).val)
    rw [←mul_assoc,←mul_assoc,inv_pow,eq,pow_add,mul_inv_cancel_right,
      ←mul_assoc,←pow_add,←eq] at z
    have m := ((w.left (ck x y^k.val)).right x).trans z
    apply (m.trans ((w.symm.left (ck x y^(k-j).val*x)).trans t)).mono
    linarith only [priceNeg (b:=b) (v:=v) (h:=h) (o:=o) j k e,p.dx,
      disp_digit p.dy j,u]

theorem shift (i j k : F) :
    WeightedNear D (roll a b v h o j - 2*v + bank b v h o j k - bank b v h o j (k-j) +
      a*center (k-j))
      (word (head x y) y i j k*x) (word (head x y) y (i+1) j (k-j)) := by
  have t := (digit p j k).left (x^i.val)
  simp only [←mul_assoc] at t
  have w := ((p.ox.add_one i).right (ck x y^(k-j).val)).right (y^j.val)
  unfold word head
  apply (t.trans w).mono
  unfold roll center
  linarith only [p.dc_digit (k-j),disp_digit p.dy j,p.hv]

#print axioms shift
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide

import Connes.Phase3Obstruction.CompassSection

/-! The slide from AtlasWalk now moves x through just the final central digit. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Atlas (Section Replica complement)
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 1800
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

def slide (b v h o : ℝ) (j : F) :=
  (j.val:ℝ)*(19-j.val)*(bend b h/2+2*step v h/19) + 2*j.val*o/19

def slope (b v h o : ℝ) (j : F) :=
  ((j.val:ℝ)-9)*bend b h + (2*j.val-19)*step v h/19 - 2*o/19

def bank (b v h o : ℝ) (j k : F) := slope b v h o j*k.val

theorem pricePos (j k : F) (hj : j.val ≤ k.val) :
    bend b h*(j.val:ℝ)*(j.val+1)/2+step v h*j.val =
      slide b v h o j+bank b v h o j k-bank b v h o j (k-j) := by
  unfold slide bank slope
  rw [ZMod.val_sub hj,Nat.cast_sub hj]
  ring

theorem priceNeg (j k : F) (hj : k.val < j.val) :
    bend b h*((-j).val:ℝ)*((-j).val-1)/2+step v h*(-j).val+2*o =
      slide b v h o j+bank b v h o j k-bank b v h o j (k-j) := by
  have u := j.val_lt
  have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
  have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val,if_neg nz]
  have eq : (k-j).val = (-j).val + k.val := by
    rw [sub_eq_add_neg,add_comm k,ZMod.val_add_of_lt (by omega)]
  unfold slide bank slope
  rw [eq,neg,Nat.cast_add,Nat.cast_sub (show j.val ≤ 19 by omega),Nat.cast_ofNat]
  ring

def roll (a b v h o : ℝ) (j : F) := slide b v h o j + 9*a+180*h+40*v+o
def axis (b v h o : ℝ) := 9*b+72*h+o+2*v

def center (k : F) := (k.val:ℝ)-9

variable (p : Section D x y a b v h o)
include p

theorem digit (j k : F) :
    WeightedNear D (slide b v h o j + bank b v h o j k - bank b v h o j (k-j)+
      a*(k-j).val+2*v+144*h)
      (y^j.val*ck x y^k.val*x) (x*y^j.val*ck x y^(k-j).val) := by
  have hj := j.val_lt
  have t := Atlas.Section.pass p.first p.dc (k-j).val
  have u := mul_le_mul_of_nonneg_right (Residue.val_bound (k-j)) p.hh
  rcases le_or_gt j.val k.val with e | e
  · have eq : j.val + (k-j).val = k.val := by rw [ZMod.val_sub e]; omega
    have w := t.left (y^j.val*ck x y^j.val)
    rw [←mul_assoc,mul_assoc (y^j.val) (ck x y^j.val),←pow_add,eq,←mul_assoc] at w
    have m := (shuffle p j.val).symm.right (ck x y^(k-j).val)
    apply (w.trans m).mono
    linarith only [pricePos (b:=b) (v:=v) (h:=h) (o:=o) j k e,
      p.dc_digit (k-j),p.hh,p.hv,u]
  · have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
    have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val, if_neg nz]
    have eq : (k-j).val = (-j).val + k.val := by
      rw [sub_eq_add_neg,add_comm k, ZMod.val_add_of_lt (by omega)]
    have w := complement p.oy j
    rw [← inv_pow] at w
    have g := t.left ((y⁻¹)^(-j).val*(ck x y)⁻¹^(-j).val)
    rw [←mul_assoc,mul_assoc ((y⁻¹)^(-j).val) ((ck x y)⁻¹^(-j).val),inv_pow (ck x y),
      eq,pow_add,inv_mul_cancel_left,←mul_assoc] at g
    rw [←pow_add,←eq,←inv_pow (ck x y)] at g
    have z := (backwards p (-j).val).symm.right (ck x y^(k-j).val)
    have m := (((w.right (ck x y^k.val)).right x).trans g).trans z
    apply (m.trans ((w.symm.left x).right _)).mono
    linarith only [priceNeg (b:=b) (v:=v) (h:=h) (o:=o) j k e,p.dx,
      p.dc_digit k,p.dc_digit (k-j),u]

theorem shift (i j k : F) :
    WeightedNear D (roll a b v h o j - 2*v + bank b v h o j k - bank b v h o j (k-j) +
      a*center (k-j))
      (section19 x y i j k*x) (section19 x y (i+1) j (k-j)) := by
  have t := (digit p j k).left (x^i.val)
  simp only [← mul_assoc] at t
  have w := ((p.ox.add_one i).right (y^j.val)).right (ck x y^(k-j).val)
  unfold section19
  apply (t.trans w).mono
  unfold roll center
  linarith only [p.dc_digit (k-j),disp_digit p.dy j]

#print axioms shift
end
end MIPStar.Connes.Phase3Obstruction.Compass

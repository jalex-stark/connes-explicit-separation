import Connes.Phase3Obstruction.AtlasTip

/-! Account for x only once in a slide. The positive route preserves
the central power immediately to its left, as does the negative route.
This avoids commuting across all the freshly introduced powers.
The notation and pass bound are from AtlasSection. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
open Atlas (Section)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

def step (v h : ℝ) := 2*h+6*v
def bend (b h : ℝ) := b+4*h

variable (p : Section D x y a b v h o)
include p

theorem shuffle (n : ℕ) :
    WeightedNear D (bend b h*(n:ℝ)*(n+1)/2+step v h*n)
      (x * y ^ n) (y ^ n * ck x y ^ n * x) := by
  let c := ck x y
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,mul_one,Nat.cast_zero,zero_div,add_zero,mul_zero,zero_mul]
    exact .refl _ _
  | succ n ih =>
    have t := ih.right y
    rw [mul_assoc x, ← pow_succ,
      show y^n*ck x y^n*x*y = y^n*(ck x y^(n+1)*y)*x by rw [pow_succ];unfold ck;group] at t
    have m := ((Atlas.Section.pass p.second p.dc (n+1)).left (y^n)).right x
    rw [← mul_assoc (y^n) y, ← pow_succ] at m
    apply (t.trans m).mono
    rw [Nat.cast_succ]
    unfold step bend
    linarith only [p.dx,p.dy,p.hh,p.hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p.hh]

theorem backwards (n : ℕ) :
    WeightedNear D (bend b h*(n:ℝ)*(n-1)/2+step v h*n)
      (x*(y⁻¹)^n) ((y⁻¹)^n*((ck x y)⁻¹)^n*x) := by
  let c := ck x y
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,mul_one,Nat.cast_zero,zero_div,add_zero,mul_zero,zero_mul]
    exact .refl _ _
  | succ j ih =>
    have b := (Atlas.Section.pass p.second p.dc j).inv.symm
    rw [mul_inv_rev,mul_inv_rev,← inv_pow] at b
    have w := ((b.left ((y⁻¹)^j)).right (c⁻¹*x))
    have t := ih.right y⁻¹
    rw [mul_assoc x,←pow_succ,
      show (y⁻¹)^j*(ck x y)⁻¹^j*x*y⁻¹ = (y⁻¹)^j*((ck x y)⁻¹^j*y⁻¹)*(c⁻¹*x) by
        unfold c ck;group] at t
    rw [←mul_assoc ((y⁻¹)^j) y⁻¹,←pow_succ,
      show (y⁻¹)^(j+1)*(ck x y)⁻¹^j*(c⁻¹*x) = (y⁻¹)^(j+1)*(ck x y)⁻¹^(j+1)*x by
        unfold c;rw [pow_succ (ck x y)⁻¹];simp only [mul_assoc]] at w
    apply (t.trans w).mono
    rw [Nat.cast_succ,disp_inv]
    unfold c step bend
    have t1 := disp_mul (ck x y)⁻¹ x D
    rw [disp_inv] at t1
    linarith only [t1,p.dx,p.dy,p.dc,disp_mul (ck x y ^ j) y D,p.dc_pow j]

theorem shift_y (i j k : F) :
    WeightedNear D (k.val*b+72*h+o) (section19 x y i j k*y) (section19 x y i (j+1) k) := by
  have e := (Atlas.Section.pass p.second p.dc k.val).left (x ^ i.val * y ^ j.val)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (x ^ i.val) (y ^ j.val) y] at e
  have t := ((p.oy.add_one j).left (x ^ i.val)).right (ck x y ^ k.val)
  apply (e.trans t).mono
  linarith only [mul_le_mul_of_nonneg_right (Residue.val_bound k) p.hh,p.dc_digit k]

#print axioms shuffle
#print axioms backwards
#print axioms shift_y
end
end MIPStar.Connes.Phase3Obstruction.Compass

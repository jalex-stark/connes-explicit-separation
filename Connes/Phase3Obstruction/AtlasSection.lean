import Connes.Phase3Obstruction.LedgerResult

/-! Keep both central commutations separately throughout ModelSection
and ModelWalk. The first costs a, the second costs b. Only b appears
in the quadratic term of each slide length. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

structure Section (D : CMatrix d) (x y : UnitaryMatrix d) (a b v h o : ℝ) : Prop where
  dx : disp x D ≤ v
  dy : disp y D ≤ v
  dc : disp (ck x y) D ≤ h
  ox : WeightedNear D o (x^19) 1
  oy : WeightedNear D o (y^19) 1
  first : WeightedNear D a (ck x y*x) (x*ck x y)
  second : WeightedNear D b (ck x y*y) (y*ck x y)

def step (a v h : ℝ) := a+2*h+4*v
def bend (b h : ℝ) := b+6*h

namespace Section
theorem pass (g : WeightedNear D a (c * u) (u * c))
    (hd : disp c D ≤ h) (n : ℕ) :
    WeightedNear D ((a+2*h) * n) (c ^ n * u) (u * c ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, mul_one, Nat.cast_zero, mul_zero]
    exact .refl _ _
  | succ n ih =>
    have g := g.left (c ^ n)
    rw [← mul_assoc, ← pow_succ, ← mul_assoc] at g
    have m := g.trans (ih.right c)
    rw [mul_assoc u, ← pow_succ] at m
    apply m.mono
    rw [Nat.cast_succ]
    linarith only [hd]

variable (p : Section D x y a b v h o)
include p

theorem hv : 0 ≤ v := (disp_pos _ _).trans p.dx
theorem hh : 0 ≤ h := (disp_pos _ _).trans p.dc
theorem dc_pow (n : ℕ) : disp (ck x y ^ n) D ≤ n*h :=
  (disp_pow _ _ _).trans (mul_le_mul_of_nonneg_left p.dc (Nat.cast_nonneg n))

theorem dc_digit (i : F) : disp (ck x y ^ i.val) D ≤ 18*h :=
  (p.dc_pow _).trans (mul_le_mul_of_nonneg_right (Residue.val_bound i) p.hh)

theorem shuffle (n : ℕ) :
    WeightedNear D (bend b h*(n:ℝ)*(n+1)/2+step a v h*n)
      (x * y ^ n) (y ^ n * x * ck x y ^ n) := by
  let c := ck x y
  have base : WeightedNear D (a+b+2*v) (x * y) (y * x * c) := by
    have g := p.second.right x
    rw [show ck x y * y * x = x * y by unfold ck; group, mul_assoc y] at g
    have e := p.first.left y
    rw [← mul_assoc y x] at e
    exact (g.trans e).mono (by linarith only [p.dx])
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_div,
      add_zero, mul_zero, zero_mul]
    exact .refl _ _
  | succ n ih =>
    have k := (pass p.second p.dc n).left (y ^ n * x)
    rw [← mul_assoc, ← mul_assoc] at k
    have t := (ih.right y).trans k
    have m := (base.left (y ^ n)).right (c ^ n)
    rw [← mul_assoc (y ^ n) x, ← mul_assoc (y ^ n) (y * x), ← mul_assoc (y ^ n) y,
      ← pow_succ, mul_assoc (y ^ (n + 1) * x), ← pow_succ'] at m
    have v := t.trans m
    rw [mul_assoc x, ← pow_succ] at v
    apply v.mono
    rw [Nat.cast_succ]
    unfold c step bend
    linarith only [p.dy, p.dc_pow n, p.hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) p.hh]

theorem backwards (n : ℕ) :
    WeightedNear D (bend b h*(n:ℝ)*(n-1)/2+step a v h*n) (x*(y⁻¹)^n)
      ((y⁻¹)^n*x*((ck x y)⁻¹)^n) := by
  let c := ck x y
  have base : WeightedNear D (a+2*h) (x*y⁻¹) (y⁻¹*x*c⁻¹) := by
    have e := (p.first.left c⁻¹).right c⁻¹
    rw [inv_mul_cancel_left, mul_assoc, mul_inv_cancel_right] at e
    unfold c at e
    have v := e.symm.left y⁻¹
    rw [show y⁻¹*((ck x y)⁻¹*x) = x*y⁻¹ by unfold ck; group, ← mul_assoc y⁻¹ x] at v
    apply v.mono
    rw [disp_inv]
    linarith only [p.dc]
  induction n with
  | zero => simp only [pow_zero,one_mul,mul_one,Nat.cast_zero,mul_zero,zero_mul,zero_add,zero_div]; exact .refl _ _
  | succ j ih =>
    have b := (Section.pass p.second p.dc j).inv.symm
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
    unfold c step bend
    linarith only [disp_mul (ck x y ^ j) y D, p.dy, p.dc_pow j, p.hh,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) p.hh]

theorem shift_y (i j k : F) :
    WeightedNear D (18*b+72*h+o) (section19 x y i j k * y) (section19 x y i (j+1) k) := by
  have e := (pass p.second p.dc k.val).left (x ^ i.val * y ^ j.val)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (x ^ i.val) (y ^ j.val) y] at e
  have t := ((p.oy.add_one j).left (x ^ i.val)).right (ck x y ^ k.val)
  apply (e.trans t).mono
  linarith only [mul_le_mul_of_nonneg_right (Residue.val_bound k) (add_nonneg p.second.pos (show 0 ≤ 2*h by linarith only [p.hh])), p.dc_digit k, p.hh]

#print axioms shuffle
#print axioms backwards
#print axioms shift_y
end Section
end
end MIPStar.Connes.Phase3Obstruction.Atlas

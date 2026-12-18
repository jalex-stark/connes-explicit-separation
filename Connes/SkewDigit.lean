module

public import Connes.SkewFare

@[expose] public section
/-! SKEW §3. Pay for one shift, using the shorter sign when
the central digit would otherwise require reduction modulo 19. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ConnesSeven ThomGame.Analysis Residue

variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ} (p : Clean δ x y)
include p

theorem digit (j k : F) :
    Near ((62+account j k-account j (k-j))*δ)
      (y^j.val*x*ck x y^k.val) (x*y^j.val*ck x y^(k-j).val) := by
  have hd := p.ox.pos
  have hj := j.val_lt
  rcases le_or_gt j.val k.val with h | h
  · have eq : j.val + (k-j).val = k.val := by rw [ZMod.val_sub h]; omega
    have t := (slides p j.val).1.symm.right (ck x y^(k-j).val)
    rw [mul_assoc, ← pow_add, eq] at t
    exact t.mono (mul_le_mul_of_nonneg_right (by linarith only [straight j k h]) hd)
  · have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
    have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val, ite_eq_right nz]
    have eq : (k-j).val = (-j).val + k.val := by
      rw [sub_eq_add_neg,add_comm k, ZMod.val_add_of_lt (by omega)]
    have a := complement p.oy j
    rw [← inv_pow] at a
    have s := (slides p (-j).val).2.symm.right (ck x y^(k-j).val)
    rw [mul_assoc, inv_pow (ck x y), eq, pow_add, inv_mul_cancel_left] at s
    rw [eq,pow_add]
    have m := ((a.right x).right (ck x y^k.val)).trans s
    apply (m.trans ((a.symm.left x).right _)).mono
    linarith only [mul_le_mul_of_nonneg_right (carry j k h) hd]

theorem shift_x (i j k : F) :
    Near ((99+account j k-account j (k-j))*δ)
      (section19 x y i j k*x) (section19 x y (i+1) j (k-j)) := by
  have e := (p.pair.first.pass k.val).left (x^i.val*y^j.val)
  simp only [← mul_assoc] at e
  have t := (digit p j k).left (x^i.val)
  simp only [← mul_assoc] at t
  have w := ((p.ox.add_one i).right (y^j.val)).right (ck x y^(k-j).val)
  unfold section19
  apply ((e.trans t).trans w).mono
  linarith only [mul_le_mul_of_nonneg_right (val_bound k) p.ox.pos]

theorem shift_y (i j k : F) :
    Near (37*δ) (section19 x y i j k*y) (section19 x y i (j+1) k) := by
  have e := (p.pair.second.pass k.val).left (x^i.val*y^j.val)
  rw [← mul_assoc (x^i.val*y^j.val), ← mul_assoc (x^i.val*y^j.val),
    mul_assoc (x^i.val) (y^j.val) y] at e
  have t := ((p.oy.add_one j).left (x^i.val)).right (ck x y ^ k.val)
  apply (e.trans t).mono
  linarith only [mul_le_mul_of_nonneg_right (val_bound k) p.ox.pos]

#print axioms shift_x
#print axioms shift_y
end MIPStar.Connes.Skew

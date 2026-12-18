module

public import Connes.ResidueSlide

@[expose] public section
/-! RESIDUE §1. Match the sign of the slide to the carry in k−j.
This avoids an approximate order calculation for the commutator. -/
namespace MIPStar.Connes.Residue
open Crown Crown.Grid ConnesSeven ThomGame.Analysis

variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

theorem complement (h : Near δ (x^19) 1) (j : F) :
    Near δ (x^j.val) (x^(-j).val)⁻¹ := by
  have g := (h.add_exponents j (-j)).right (x^(-j).val)⁻¹
  rwa [add_neg_cancel, ZMod.val_zero, pow_zero, one_mul, mul_inv_cancel_right] at g

theorem Clean.digit (p : Clean δ x y) (j k : F) :
    Near (191*δ) (y^j.val*x*ck x y^k.val) (x*y^j.val*ck x y^(k-j).val) := by
  have hd := p.ox.pos
  have hj := j.val_lt
  rcases le_or_gt j.val k.val with h | h
  · have eq : j.val + (k-j).val = k.val := by rw [ZMod.val_sub h]; omega
    have t := (p.slides j.val (by omega)).1.symm.right (ck x y^(k-j).val)
    rw [mul_assoc, ← pow_add, eq] at t
    exact t.mono (by linarith only [hd])
  · have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
    have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val, ite_eq_right nz]
    have eq : (k-j).val = (-j).val + k.val := by
      rw [sub_eq_add_neg,add_comm k, ZMod.val_add_of_lt (by omega)]
    have a := complement p.oy j
    rw [← inv_pow] at a
    have s := (p.slides (-j).val (by omega)).2.symm.right (ck x y^(k-j).val)
    rw [mul_assoc, inv_pow (ck x y), eq, pow_add, inv_mul_cancel_left] at s
    rw [eq,pow_add]
    have m := ((a.right x).right (ck x y^k.val)).trans s
    apply (m.trans ((a.symm.left x).right _)).mono
    linarith only [hd]

theorem val_bound (k : F) : (k.val : ℝ) ≤ 18 := by
  have g := k.val_lt
  exact_mod_cast (show k.val ≤ 18 by omega)

theorem Clean.shift_x (p : Clean δ x y) (i j k : F) :
    Near (228*δ) (section19 x y i j k * x) (section19 x y (i+1) j (k-j)) := by
  have e := (p.pair.first.pass k.val).left (x^i.val*y^j.val)
  simp only [← mul_assoc] at e
  have t := (p.digit j k).left (x^i.val)
  simp only [← mul_assoc] at t
  have w := ((p.ox.add_one i).right (y^j.val)).right (ck x y^(k-j).val)
  have z := (e.trans t).trans w
  unfold section19
  apply z.mono
  linarith only [mul_le_mul_of_nonneg_right (val_bound k) p.ox.pos]

theorem Clean.shift_y (p : Clean δ x y) (i j k : F) :
    Near (228*δ) (section19 x y i j k * y) (section19 x y i (j+1) k) := by
  have u := p.oy.pos
  exact (Grid.shift_y p.pair (p.oy.mono (by linarith only [u])) i j k).mono
    (by linarith only [u])

#print axioms Clean.shift_x
end MIPStar.Connes.Residue

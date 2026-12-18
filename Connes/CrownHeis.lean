module

public import Connes.CrownAngle
public import Connes.CrownPairs

@[expose] public section
/-! FINITE2 §2. Controlled multiplication in the Heisenberg normal form. It
suffices to multiply by one of the two positive letters, then iterate. -/
namespace MIPStar.Connes.Crown

open ConnesSeven ThomGame.Analysis Grid

variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

theorem Near.pass (h : Near δ (ck x y) 1) (n : ℕ) :
    Near (n*δ) (x^n*y) (y*x^n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_mul]
    exact .refl _
  | succ n ih =>
    have g := (Near.ck_one.mp h).left (x^n)
    rw [← mul_assoc, ← pow_succ, ← mul_assoc] at g
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    have m := g.trans (ih.right x)
    simpa only [pow_succ, mul_assoc] using m

/-- Reducing one sum of representatives costs just one order law. -/
theorem Near.add_exponents (h : Near δ (x^19) 1) (a b : F) :
    Near δ (x^a.val*x^b.val) (x^(a+b).val) := by
  rw [← pow_add]
  rcases lt_or_ge (a.val+b.val) 19 with g | g
  · rw [ZMod.val_add_of_lt g]
    exact (Near.refl _).mono h.pos
  · rw [ZMod.val_add_val_of_le g, pow_add]
    simpa only [mul_one] using h.left (x^(a+b).val)

theorem Near.add_one (h : Near δ (x^19) 1) (a : F) :
    Near δ (x^a.val*x) (x^(a+1).val) := by
  simpa only [show (1 : F).val = 1 by decide, pow_one] using h.add_exponents a 1

namespace Pair

theorem shuffle (p : Pair δ x y) (n : ℕ) :
    Near (((n : ℝ)^2+n)*δ) (x*y^n) (y^n*x*ck x y^n) := by
  let c := ck x y
  have hd := p.first.pos
  have base : Near (δ+δ) (x*y) (y*x*c) := by
    have g := (Near.ck_one.mp p.second).right x
    rw [show ck x y*y*x = x*y by unfold ck; group, mul_assoc y] at g
    have e := (Near.ck_one.mp p.first).left y
    rw [← mul_assoc y x] at e
    exact g.trans e
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, zero_mul]
    exact .refl _
  | succ n ih =>
    have k := (p.second.pass n).left (y^n*x)
    rw [← mul_assoc, ← mul_assoc] at k
    have t := (ih.right y).trans k
    have m := (base.left (y^n)).right (c^n)
    rw [← mul_assoc (y^n) x, ← mul_assoc (y^n) (y*x), ← mul_assoc (y^n) y,
      ← pow_succ, mul_assoc (y^(n+1)*x), ← pow_succ'] at m
    have v := t.trans m
    rw [mul_assoc x, ← pow_succ] at v
    apply v.mono
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd]

theorem central_power (p : Pair δ x y) (h : Near δ (y^19) 1) :
    Near (382*δ) ((ck x y)^19) 1 := by
  have e := (h.right x).right (ck x y ^ 19)
  rw [one_mul] at e
  have m := h.left x
  rw [mul_one] at m
  have k := (e.symm.trans (p.shuffle 19).symm).trans m
  have r := k.left x⁻¹
  rw [inv_mul_cancel_left, inv_mul_cancel] at r
  exact r.mono (by norm_num; linarith)

end Pair

namespace Grid

noncomputable section

/-- The normal form with the commutator at the far right. -/
def section19 (x y : UnitaryMatrix d) (i j k : F) :=
  x^i.val * y^j.val * ck x y^k.val

private theorem digit (n : F) : (n.val : ℝ) ≤ 18 := by
  have h := n.val_lt
  exact_mod_cast (show n.val ≤ 18 by omega)

theorem shift_y (p : Pair δ x y) (h : Near δ (y^19) 1) (i j k : F) :
    Near (20*δ) (section19 x y i j k * y) (section19 x y i (j+1) k) := by
  have e := (p.second.pass k.val).left (x^i.val*y^j.val)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (x^i.val) (y^j.val) y] at e
  have t := ((h.add_one j).left (x^i.val)).right (ck x y ^ k.val)
  have v := e.trans t
  apply v.mono
  nlinarith [digit k, h.pos]

theorem shift_x (p : Pair δ x y) (hx : Near δ (x^19) 1) (hy : Near δ (y^19) 1)
    (i j k : F) :
    Near (1024*δ) (section19 x y i j k * x) (section19 x y (i+1) j (k-j)) := by
  let c := ck x y
  have e := (p.first.pass k.val).left (x^i.val*y^j.val)
  rw [← mul_assoc, ← mul_assoc] at e
  have w := (p.central_power hy).add_exponents j (k-j)
  rw [add_sub_cancel] at w
  have m := w.symm.left (x^i.val*y^j.val*x)
  rw [← mul_assoc] at m
  have l := ((p.shuffle j.val).symm.left (x^i.val)).right (c^(k-j).val)
  simp only [← mul_assoc] at l
  have n := ((hx.add_one i).right (y^j.val)).right (c^(k-j).val)
  have g := ((e.trans m).trans l).trans n
  apply g.mono
  have a := digit j
  have b := digit k
  have r : (j.val : ℝ)^2+(j.val : ℝ) ≤ 342 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right b hx.pos, mul_le_mul_of_nonneg_right r hx.pos,
    hx.pos]

#print axioms shift_x
#print axioms shift_y

end
end Grid
end MIPStar.Connes.Crown

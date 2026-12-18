module

public import Connes.FiveSharp.WeightedHeis

@[expose] public section
/-!
# Weighted bounds on all 19 powers and their inverses

The section identities follow CrownHeis and CrownPowers. The weighted
estimates keep track of the cost of each right suffix. For the words used
by the lift, every exponent is at most 18.
-/

namespace MIPStar.Connes.FiveSharp

open Crown Crown.Grid ThomGame.Analysis ConnesSeven

variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {θ : ℝ}

private theorem digit (i : F) : (i.val : ℝ) ≤ 18 := by
  have h := i.val_lt
  exact_mod_cast (show i.val ≤ 18 by omega)

theorem disp_digit (hx : disp x D ≤ θ) (i : F) :
    disp (x ^ i.val) D ≤ 18 * θ :=
  (disp_pow x i.val D).trans (mul_le_mul (digit i) hx (disp_pos _ _) (by norm_num))

namespace WeightedLocal

variable (p : WeightedLocal D θ x y)
include p

theorem dc_digit (i : F) : disp (ck x y ^ i.val) D ≤ 72 * θ := by
  linarith only [p.dc_pow i.val, mul_le_mul_of_nonneg_right (digit i) p.pos]

theorem shift_y (i j k : F) :
    WeightedNear D (512 * θ) (section19 x y i j k * y) (section19 x y i (j+1) k) := by
  have e := (weighted_pass p.second_swap p.dc k.val).left (x ^ i.val * y ^ j.val)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (x ^ i.val) (y ^ j.val) y] at e
  have t := ((p.oy.add_one j).left (x ^ i.val)).right (ck x y ^ k.val)
  apply (e.trans t).mono
  linarith only [mul_le_mul_of_nonneg_right (digit k) p.pos, p.dc_digit k, p.pos]

theorem shift_x (i j k : F) :
    WeightedNear D (16384 * θ) (section19 x y i j k * x)
      (section19 x y (i+1) j (k-j)) := by
  let c := ck x y
  have e := (weighted_pass p.first_swap p.dc k.val).left (x ^ i.val * y ^ j.val)
  rw [← mul_assoc, ← mul_assoc] at e
  have w := p.central_power.add_exponents j (k-j)
  rw [add_sub_cancel] at w
  have m := w.symm.left (x ^ i.val * y ^ j.val * x)
  rw [← mul_assoc] at m
  have l := ((p.shuffle j.val).symm.left (x ^ i.val)).right (c ^ (k-j).val)
  simp only [← mul_assoc] at l
  have n := ((p.ox.add_one i).right (y ^ j.val)).right (c ^ (k-j).val)
  apply (((e.trans m).trans l).trans n).mono
  have hr : (j.val : ℝ) ^ 2 + j.val ≤ 342 := by
    have h := digit j
    linarith only [h, pow_le_pow_left₀ (Nat.cast_nonneg j.val) h 2]
  unfold c
  linarith only [p.pos, p.dc_digit (k-j), disp_digit p.dy j,
    mul_le_mul_of_nonneg_right hr p.pos, mul_le_mul_of_nonneg_right (digit k) p.pos]

theorem shifts (n : ℕ) (i j k : F) :
    WeightedNear D (n * (16386 * θ)) (section19 x y i j k * x ^ n)
      (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (n * (16386 * θ)) (section19 x y i j k * y ^ n)
      (section19 x y i (j+n) k) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero, sub_zero]
    exact ⟨.refl _ _, .refl _ _⟩
  | succ n ih =>
    have a := (ih.1.right x).trans (p.shift_x (i+n) j (k-n*j))
    have b := (ih.2.right y).trans (p.shift_y i (j+n) k)
    simp only [pow_succ, ← mul_assoc (section19 x y i j k), Nat.cast_succ, add_mul,
      one_mul, ← add_assoc, ← sub_sub]
    exact ⟨a.mono (by linarith only [p.dx]), b.mono (by linarith only [p.dy, p.pos])⟩

theorem power_bound (n i j k : F) :
    WeightedNear D (320000 * θ) (section19 x y i j k * x ^ n.val)
      (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (320000 * θ) (section19 x y i j k * y ^ n.val)
      (section19 x y i (j+n) k) := by
  have h := p.shifts n.val i j k
  rw [ZMod.natCast_zmod_val] at h
  have l : n.val * (16386 * θ) ≤ 320000 * θ := by
    linarith only [p.pos, mul_le_mul_of_nonneg_right (digit n) p.pos]
  exact ⟨h.1.mono l, h.2.mono l⟩

theorem powers (n i j k : F) :
    WeightedNear D (2 ^ 19 * θ) (section19 x y i j k * x ^ n.val)
      (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (2 ^ 19 * θ) (section19 x y i j k * y ^ n.val)
      (section19 x y i (j+n) k) := by
  have h := p.power_bound n i j k
  have l : 320000 * θ ≤ 2 ^ 19 * θ := by linarith only [p.pos]
  exact ⟨h.1.mono l, h.2.mono l⟩

theorem inverse_powers (n i j k : F) :
    WeightedNear D (2 ^ 19 * θ) (section19 x y i j k * (x ^ n.val)⁻¹)
      (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (2 ^ 19 * θ) (section19 x y i j k * (y ^ n.val)⁻¹)
      (section19 x y i (j-n) k) := by
  have a := (p.power_bound n (i-n) j (k+n*j)).1.symm.right (x ^ n.val)⁻¹
  have b := (p.power_bound n i (j-n) k).2.symm.right (y ^ n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  exact ⟨a.mono (by linarith only [p.pos, disp_digit p.dx n]),
    b.mono (by linarith only [p.pos, disp_digit p.dy n])⟩

end WeightedLocal
end MIPStar.Connes.FiveSharp

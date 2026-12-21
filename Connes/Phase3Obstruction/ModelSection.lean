import Connes.Phase3Obstruction.SharpFees
import Connes.Phase3Obstruction.CreditInputs
import Connes.Phase3Obstruction.CreditReserve

/-! Adapt Accel.Section and Accel.Powers to just (a,b) or (b,a).
Here both generator displacements are at most 3ε, and their
commutator displacement is at most 8ε. The centrality tolerances
never have to account for a change of representatives. -/
namespace MIPStar.Connes.Phase3Obstruction.Model
set_option maxHeartbeats 700000
open Crown Crown.Grid AltPort ConnesSeven FiveSharp
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {θ : ℝ}

structure Section (D : CMatrix d) (θ : ℝ) (x y : UnitaryMatrix d) : Prop where
  dx : disp x D ≤ 3*θ
  dy : disp y D ≤ 3*θ
  dc : disp (ck x y) D ≤ 8 * θ
  ox : WeightedNear D (300*θ) (x^19) 1
  oy : WeightedNear D (300*θ) (y^19) 1
  first : WeightedNear D (184*θ) (ck (ck x y) x) 1
  second : WeightedNear D (184*θ) (ck (ck x y) y) 1

namespace Section
theorem pass (h : WeightedNear D (206 * θ) (c * u) (u * c))
    (hd : disp c D ≤ 8 * θ) (n : ℕ) :
    WeightedNear D (222 * n * θ) (c ^ n * u) (u * c ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, mul_one, Nat.cast_zero, mul_zero, zero_mul]
    exact .refl _ _
  | succ n ih =>
    have g := h.left (c ^ n)
    rw [← mul_assoc, ← pow_succ, ← mul_assoc] at g
    have m := g.trans (ih.right c)
    rw [mul_assoc u, ← pow_succ] at m
    apply m.mono
    rw [Nat.cast_succ]
    linarith only [hd]

variable (p : Section D θ x y)
include p

theorem pos : 0 ≤ θ := by linarith only [p.ox.pos]

theorem dc_pow (n : ℕ) : disp (ck x y ^ n) D ≤ 8 * n * θ :=
  (disp_pow (ck x y) n D).trans
    ((mul_le_mul_of_nonneg_left p.dc (Nat.cast_nonneg n)).trans_eq (by ring))

theorem first_swap : WeightedNear D (206 * θ) (ck x y * x) (x * ck x y) := by
  apply p.first.ck_one.mono
  linarith only [disp_mul x (ck x y) D, p.dx, p.dc]

theorem second_swap : WeightedNear D (206 * θ) (ck x y * y) (y * ck x y) := by
  apply p.second.ck_one.mono
  linarith only [disp_mul y (ck x y) D, p.dy, p.dc]

theorem shuffle (n : ℕ) :
    WeightedNear D ((119 * (n : ℝ)^2 + 305*n) * θ)
      (x * y ^ n) (y ^ n * x * ck x y ^ n) := by
  let c := ck x y
  have base : WeightedNear D (418 * θ) (x * y) (y * x * c) := by
    have g := p.second_swap.right x
    rw [show ck x y * y * x = x * y by unfold ck; group, mul_assoc y] at g
    have e := p.first_swap.left y
    rw [← mul_assoc y x] at e
    exact (g.trans e).mono (by linarith only [p.dx])
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, mul_zero, zero_mul]
    exact .refl _ _
  | succ n ih =>
    have k := (pass p.second_swap p.dc n).left (y ^ n * x)
    rw [← mul_assoc, ← mul_assoc] at k
    have t := (ih.right y).trans k
    have m := (base.left (y ^ n)).right (c ^ n)
    rw [← mul_assoc (y ^ n) x, ← mul_assoc (y ^ n) (y * x), ← mul_assoc (y ^ n) y,
      ← pow_succ, mul_assoc (y ^ (n + 1) * x), ← pow_succ'] at m
    have v := t.trans m
    rw [mul_assoc x, ← pow_succ] at v
    apply v.mono
    rw [Nat.cast_succ]
    unfold c
    linarith only [p.dy, p.dc_pow n, p.pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) p.pos]

theorem dc_digit (i : F) : disp (ck x y ^ i.val) D ≤ 144 * θ := by
  linarith only [p.dc_pow i.val, mul_le_mul_of_nonneg_right (Residue.val_bound i) p.pos]

theorem shift_y (i j k : F) :
    WeightedNear D (4584 * θ) (section19 x y i j k * y) (section19 x y i (j+1) k) := by
  have e := (pass p.second_swap p.dc k.val).left (x ^ i.val * y ^ j.val)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (x ^ i.val) (y ^ j.val) y] at e
  have t := ((p.oy.add_one j).left (x ^ i.val)).right (ck x y ^ k.val)
  apply (e.trans t).mono
  linarith only [mul_le_mul_of_nonneg_right (Residue.val_bound k) p.pos, p.dc_digit k, p.pos]

#print axioms shuffle
#print axioms shift_y
end Section
end MIPStar.Connes.Phase3Obstruction.Model

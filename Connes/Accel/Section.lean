module

public import Connes.Weighted.Moves
public import Connes.FiveSharp.WeightedPowers

@[expose] public section
/-! A refined version of FiveSharp.WeightedHeis and WeightedPowers.
The elementary shifts use the same section identities, now with
different scales for displacement, order and centrality. -/

namespace MIPStar.Connes.Accel

open Crown Crown.Grid ThomGame.Analysis ConnesSeven FiveSharp
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {θ : ℝ}

structure Section (D : CMatrix d) (θ : ℝ) (x y : UnitaryMatrix d) : Prop where
  dx : disp x D ≤ 7*θ
  dy : disp y D ≤ 7*θ
  ox : WeightedNear D (300*θ) (x^19) 1
  oy : WeightedNear D (300*θ) (y^19) 1
  first : WeightedNear D (1200*θ) (ck (ck x y) x) 1
  second : WeightedNear D (1200*θ) (ck (ck x y) y) 1

namespace Section
theorem pass (h : WeightedNear D (1270 * θ) (c * u) (u * c))
    (hd : disp c D ≤ 28 * θ) (n : ℕ) :
    WeightedNear D (1326 * n * θ) (c ^ n * u) (u * c ^ n) := by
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

theorem dc : disp (ck x y) D ≤ 28 * θ := by
  linarith only [disp_ck x y D, p.dx, p.dy]

theorem dc_pow (n : ℕ) : disp (ck x y ^ n) D ≤ 28 * n * θ :=
  (disp_pow (ck x y) n D).trans
    ((mul_le_mul_of_nonneg_left p.dc (Nat.cast_nonneg n)).trans_eq (by ring))

theorem first_swap : WeightedNear D (1270 * θ) (ck x y * x) (x * ck x y) := by
  apply p.first.ck_one.mono
  linarith only [disp_mul x (ck x y) D, p.dx, p.dc]

theorem second_swap : WeightedNear D (1270 * θ) (ck x y * y) (y * ck x y) := by
  apply p.second.ck_one.mono
  linarith only [disp_mul y (ck x y) D, p.dy, p.dc]

theorem shuffle (n : ℕ) :
    WeightedNear D ((691 * (n : ℝ)^2 + 1890*n) * θ)
      (x * y ^ n) (y ^ n * x * ck x y ^ n) := by
  let c := ck x y
  have base : WeightedNear D (2554 * θ) (x * y) (y * x * c) := by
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

theorem central_power : WeightedNear D (288000 * θ) ((ck x y) ^ 19) 1 := by
  have e := (p.oy.right x).right (ck x y ^ 19)
  rw [one_mul] at e
  have m := p.oy.left x
  rw [mul_one] at m
  have k := (e.symm.trans (p.shuffle 19).symm).trans m
  have r := k.left x⁻¹
  rw [inv_mul_cancel_left, inv_mul_cancel] at r
  apply r.mono
  have hd := p.dc_pow 19
  norm_num only [Nat.cast_ofNat] at hd ⊢
  linarith only [hd, p.dx, p.pos]

#print axioms central_power
end Section
end MIPStar.Connes.Accel

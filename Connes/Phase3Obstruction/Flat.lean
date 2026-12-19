import Connes.Phase3Obstruction.Rate

/-! Where the two lamps commute approximately, remove the commutator
digit directly and compare ordinary products of powers. This pays much
less than the general comparison on a Heisenberg section. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted FiveSharp ConnesSeven Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 670000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {e θ : ℝ}

theorem dropDigit (h : WeightedNear D e x 1) (n : ℕ) :
    WeightedNear D (n*e) (x^n) 1 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    exact .refl _ _
  | succ n ih =>
    have w := h.left (x^n)
    rw [mul_one,←pow_succ] at w
    exact (w.trans ih).mono (by rw [Nat.cast_succ]; linarith)

theorem commuteDigit (h : WeightedNear D e (x*y) (y*x)) (n : ℕ) :
    WeightedNear D (n*(e+2*disp x D)) (x^n*y) (y*x^n) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,mul_one,Nat.cast_zero,zero_mul]
    exact .refl _ _
  | succ n ih =>
    have l := h.left (x^n)
    have r := ih.right x
    rw [← mul_assoc,← pow_succ,← mul_assoc] at l
    rw [mul_assoc y,←pow_succ] at r
    exact (l.trans r).mono (by rw [Nat.cast_succ]; linarith)

variable (p : Section D θ x y) (h : WeightedNear D (340*θ) (ck x y) 1)
include h p

theorem commuteFlat (i j : F) :
    WeightedNear D (124100*θ) (y^j.val*x^i.val) (x^i.val*y^j.val) := by
  have v : WeightedNear D (368*θ) (x*y) (y*x) :=
    h.ck_one.mono (by linarith only [disp_mul y x D,p.dx,p.dy])
  have l : WeightedNear D (6876*θ) (x^i.val*y) (y*x^i.val) := by
    apply (commuteDigit v i.val).mono
    linarith only [mul_le_mul_of_nonneg_left p.dx (Nat.cast_nonneg (α:=ℝ) i.val),
      mul_le_mul_of_nonneg_right (Residue.val_bound i) p.pos]
  apply (commuteDigit l.symm j.val).mono
  linarith only [mul_le_mul_of_nonneg_left p.dy (Nat.cast_nonneg (α:=ℝ) j.val),
    mul_le_mul_of_nonneg_right (Residue.val_bound j) p.pos,p.pos]

theorem dropFlat (i j k : F) :
    WeightedNear D (6120*θ) (section19 x y i j k) (x^i.val*y^j.val) := by
  have w := (dropDigit h k.val).left (x^i.val*y^j.val)
  rw [mul_one] at w
  exact w.mono (by linarith only [mul_le_mul_of_nonneg_right (Residue.val_bound k) p.pos])

theorem flatForward (n i j k : F) :
    WeightedNear D (139000*θ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (139000*θ) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) := by
  have d := dropFlat p h i j k
  constructor
  · have a := (commuteFlat p h n j).left (x^i.val)
    rw [← mul_assoc,← mul_assoc] at a
    have b := (p.ox.add_exponents i n).right (y^j.val)
    apply ((((d.right _).trans a).trans b).trans (dropFlat p h (i+n) j (k-n*j)).symm).mono
    linarith only [disp_digit p.dx n,disp_digit p.dy j,p.pos]
  · have a := (p.oy.add_exponents j n).left (x^i.val)
    rw [← mul_assoc] at a
    apply (((d.right _).trans a).trans (dropFlat p h i (j+n) k).symm).mono
    linarith only [disp_digit p.dy n,p.pos]

theorem flatBounds (n i j k : F) :
    WeightedNear D (140000*θ) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (140000*θ) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (140000*θ) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (140000*θ) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have u := flatForward p h n i j k
  have a := (flatForward p h n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (flatForward p h n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  exact ⟨u.1.mono (by linarith only [p.pos]),u.2.mono (by linarith only [p.pos]),
    a.mono (by linarith only [p.pos,disp_digit p.dx n]),
    b.mono (by linarith only [p.pos,disp_digit p.dy n])⟩

#print axioms flatBounds
end MIPStar.Connes.Phase3Obstruction

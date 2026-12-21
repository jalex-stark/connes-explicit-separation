import Connes.Phase3Obstruction.LedgerInvoice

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

end Section
end
end MIPStar.Connes.Phase3Obstruction.Atlas

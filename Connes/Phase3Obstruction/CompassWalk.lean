import Connes.Phase3Obstruction.CompassDigit

/-! The accumulated charge for moving through the central powers
equals its mean plus the sum of translates of the centered digit. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Atlas (Section Replica complement)
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

def weight (n : ℕ) (j k : F) := ∑ i ∈ range n, center (k-((i:F)+1)*j)
def advance (n j k : F) :=
  if n.val ≤ 9 then weight n.val j k else weight (-n).val j (k-n*j)

theorem walk (p : Section D x y a b v h o) (n : ℕ) (i j k : F) :
    WeightedNear D (roll a b v h o j*n+bank b v h o j k-bank b v h o j (k-n*j)+a*weight n j k)
      (section19 x y i j k*x^n) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D ((axis b v h o+b*center k)*n) (section19 x y i j k*y^n) (section19 x y i (j+n) k) := by
  unfold axis weight
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero,zero_add,
      sub_self,range_zero,sum_empty]
    exact ⟨.refl _ _,.refl _ _⟩
  | succ n ih =>
    have m := (ih.1.right x).trans (shift p (i+n) j (k-n*j))
    have w := (ih.2.right y).trans (shift_y p i (j+n) k)
    simp only [add_mul,one_mul,←sub_sub] at m
    simp only [pow_succ, ← mul_assoc (section19 x y i j k), Nat.cast_succ, add_mul,
      one_mul, ← add_assoc, ← sub_sub, sum_range_succ]
    refine ⟨m.mono (by linarith only [p.dx]),w.mono ?_⟩
    unfold center
    linarith only [p.dy]

#print axioms walk
end
end MIPStar.Connes.Phase3Obstruction.Compass

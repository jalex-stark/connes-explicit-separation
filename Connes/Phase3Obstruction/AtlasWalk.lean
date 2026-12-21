import Connes.Phase3Obstruction.AtlasSection

/-! An affine potential in the central digit. Its coefficient is the
difference of the two slide prices divided by 19. Consequently the
amortized charge is the exact weighted average of their bounds. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

def slide (a b v h o : ℝ) (j : F) :=
  (j.val:ℝ)*(19-j.val)*(bend b h/2+2*step a v h/19) + 2*j.val*o/19

def roll (a b v h o : ℝ) (j : F) := slide a b v h o j + 18*a+180*h+40*v+o
def axis (b v h o : ℝ) := 18*b+72*h+o+2*v

theorem complement (u : WeightedNear D o (x^19) 1) (i : F) :
    WeightedNear D o (x^i.val) (x^(-i).val)⁻¹ := by
  have m := (u.add_exponents (-i) i).left (x^(-i).val)⁻¹
  simpa only [neg_add_cancel,ZMod.val_zero,pow_zero,inv_mul_cancel_left,mul_one] using m

namespace Section
variable (p : Section D x y a b v h o)
include p

end Section
end
end MIPStar.Connes.Phase3Obstruction.Atlas

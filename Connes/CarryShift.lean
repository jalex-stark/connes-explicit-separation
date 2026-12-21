import Connes.SkewFare
import Connes.Accel.Powers

/-! A signed calculation on the right-weighted characteristic-19 section.
The central digit is never reduced by applying an approximate order law.
Use a backwards slide exactly when the unsigned subtraction would borrow. -/
namespace MIPStar.Connes.Carry
open Crown Crown.Grid ConnesSeven AltPort FiveSharp Accel
open Skew (fare account spread straight carry)
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {θ : ℝ}

/-- Convert a positive residue to its complementary inverse using a free left prefix. -/
theorem complement (h : WeightedNear D (300*θ) (x^19) 1) (i : F) :
    WeightedNear D (300*θ) (x^i.val) (x^(-i).val)⁻¹ := by
  have a := (h.add_exponents (-i) i).left (x^(-i).val)⁻¹
  simpa only [neg_add_cancel, ZMod.val_zero, pow_zero, inv_mul_cancel_left, mul_one] using a

variable (p : Section D θ x y)
include p

end MIPStar.Connes.Carry

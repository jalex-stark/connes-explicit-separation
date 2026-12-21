import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Group

/-! A small hypothesis on groups of unitaries. The deduction of this
particular hypothesis from the two commutant internalities is in
KAZHDAN.md, NORMALIZATION.md and SEVEN.md. All letters are arbitrary
group elements. No literal involution constraints on y or z are needed. -/
namespace MIPStar.ConnesSeven

variable {G : Type*} [Group G]

/-- Conjugation, with the acting letter first. -/
def ad (x y : G) := x * y * x⁻¹

/-- The word xyx⁻¹y⁻¹. -/
def ck (x y : G) := x * y * (y * x)⁻¹

theorem formula (x y : G) : ck x y = x * y * x⁻¹ * y⁻¹ := by
  rw [ck, mul_inv_rev, mul_assoc (x*y)]

end MIPStar.ConnesSeven

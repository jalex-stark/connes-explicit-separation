import Connes.SevenSpec
import Connes.Shift

/-! A six-generator action. Cyclic monomial substitution and one
shear replace the entire family of exponent changes. -/
namespace MIPStar.ConnesSeven
open ConnesModel ConnesRel

section
variable {G H : Type*} [Group G] [Group H] {a b c r t y : G}

theorem map_ad (f : G →* H) (u v : G) : f (ad u v) = ad (f u) (f v) := by
  rw [ad, map_mul, map_mul, map_inv, ad]

theorem map_ck (f : G →* H) (u v : G) : f (ck u v) = ck (f u) (f v) := by
  rw [ck, map_mul, map_mul, map_inv, map_mul, ck]

theorem ck_cm (u v : G) : ck u v = cm u v := formula _ _
theorem ad_eq (u v : G) : ad u v = MulAut.conj u v := rfl

end

/-- The cyclic permutation of the exponent lattice. -/
def spin : AddAut Z where
  toFun p := (p.2.2,p.1,p.2.1)
  invFun p := (p.2.1,p.2.2,p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end MIPStar.ConnesSeven

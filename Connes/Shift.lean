import Connes.Elementary
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pi.Lemmas

/-! The Laurent shift model over the field of five elements, realized on
functions on ℤ³ instead of on formal Laurent polynomials. -/
namespace MIPStar.ConnesModel
open ConnesRel

/-- Lattice of exponents. -/
abbrev Z := Vec ℤ

/-- Lattice action of a shear. -/
def sigma (r : Pair) : AddAut Z := E r (AddMonoidHom.id ℤ)

end MIPStar.ConnesModel

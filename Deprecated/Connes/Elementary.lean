import Connes.Elementary
import Deprecated.Connes.Transport

/-! Declarations formerly in `Connes.Elementary` that no main theorem uses. -/

/-! Transvections over any additive abelian group. These will act on
triples of integer exponents and on triples of coefficient functions. -/
namespace MIPStar.ConnesModel
open ConnesRel

variable {A : Type} [AddCommGroup A] {a b c : Pair}

theorem E_inv (r : Pair) (f : A →+ A) (x : Vec A) :
    (E r f)⁻¹ x = row (-f) x r := rfl

theorem comm_rev {G : Type} [Group G] {u v : G} (h : cm u v = 1) : cm v u = 1 :=
  (comm_iff _ _).mpr ((comm_iff _ _).mp h).symm

end MIPStar.ConnesModel

module

public import Connes.Transport
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic.Abel

@[expose] public section
/-! Transvections over any additive abelian group. These will act on
triples of integer exponents and on triples of coefficient functions. -/
namespace MIPStar

/-- In this construction, the group of additive automorphisms is written
multiplicatively. Its product is the composition that Mathlib now writes
as addition in `AddAut`. Keep this notation local to MIPStar. -/
scoped instance {A : Type*} [Add A] : Group (AddAut A) where
  mul f g := f + g
  one := 0
  inv f := -f
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul_cancel := neg_add_cancel

namespace AutComposition

variable {A : Type*} [Add A]

theorem mul_apply (e f : AddAut A) (a : A) : (e * f) a = e (f a) := rfl
theorem one_apply (a : A) : (1 : AddAut A) a = a := rfl
theorem inv_apply_self (e : AddAut A) (a : A) : e⁻¹ (e a) = a := e.symm_apply_apply a
theorem apply_inv_self (e : AddAut A) (a : A) : e (e⁻¹ a) = a := e.apply_symm_apply a

end AutComposition
end MIPStar

namespace MIPStar.ConnesModel
open ConnesRel

/-- The six orderings of three distinct indices, in root-pair notation. -/
inductive Oriented : Pair → Pair → Pair → Prop where
  | o123 : Oriented .r12 .r23 .r13
  | o132 : Oriented .r13 .r32 .r12
  | o213 : Oriented .r21 .r13 .r23
  | o231 : Oriented .r23 .r31 .r21
  | o312 : Oriented .r31 .r12 .r32
  | o321 : Oriented .r32 .r21 .r31

/-- Three coordinates. -/
abbrev Vec (A : Type) := A × A × A

variable {A : Type} [AddCommGroup A] {a b c : Pair}

/-- Elementary row operation with coefficient an additive map. -/
def row (f : A →+ A) (x : Vec A) : Pair → Vec A
  | .r12 => (x.1 + f x.2.1, x.2.1, x.2.2)
  | .r13 => (x.1 + f x.2.2, x.2.1, x.2.2)
  | .r21 => (x.1, x.2.1 + f x.1, x.2.2)
  | .r23 => (x.1, x.2.1 + f x.2.2, x.2.2)
  | .r31 => (x.1, x.2.1, x.2.2 + f x.1)
  | .r32 => (x.1, x.2.1, x.2.2 + f x.2.1)

/-- The elementary row operation as an automorphism. -/
def E (r : Pair) (f : A →+ A) : AddAut (Vec A) where
  toFun x := row f x r
  invFun x := row (-f) x r
  left_inv x := by cases r <;> simp [row]
  right_inv x := by cases r <;> simp [row]
  map_add' x y := by cases r <;> simp [row, Prod.ext_iff] <;> abel

theorem E_apply (r : Pair) (f : A →+ A) (x : Vec A) : E r f x = row f x r := rfl
theorem E_inv (r : Pair) (f : A →+ A) (x : Vec A) :
    (E r f)⁻¹ x = row (-f) x r := rfl

theorem cm_iff {G : Type} [Group G] (u v w : G) : cm u v = w ↔ u*v = w*v*u := by
  rw [cm, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]

theorem comm_iff {G : Type} [Group G] (u v : G) : cm u v = 1 ↔ u*v = v*u := by
  rw [cm_iff, one_mul]

theorem comm_rev {G : Type} [Group G] {u v : G} (h : cm u v = 1) : cm v u = 1 :=
  (comm_iff _ _).mpr ((comm_iff _ _).mp h).symm

theorem E_add (r : Pair) (f g : A →+ A) : E r (f+g) = E r f * E r g := by
  apply AddEquiv.ext
  intro x
  cases r <;> simp [AutComposition.mul_apply, E_apply, row] <;> abel

theorem E_zero (r : Pair) : E r (0 : A →+ A) = 1 := by
  apply AddEquiv.ext
  intro x
  cases r <;> simp [E_apply, row]

theorem E_pow (r : Pair) (f : A →+ A) (n : ℕ) : E r f ^ n = E r (n • f) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, E_zero]
  | succ n h => rw [pow_succ, h, succ_nsmul, E_add]

theorem self_comm (r : Pair) (f g : A →+ A) : cm (E r f) (E r g) = 1 := by
  rw [comm_iff, ← E_add, ← E_add, add_comm]

theorem col_comm (o : Oriented a b c) (f g : A →+ A) :
    cm (E b f) (E c g) = 1 := by
  rw [comm_iff]
  apply AddEquiv.ext
  intro x
  cases o <;> simp [E_apply, row]

theorem row_comm (o : Oriented a b c) (f g : A →+ A) :
    cm (E a f) (E c g) = 1 := by
  rw [comm_iff]
  apply AddEquiv.ext
  intro x
  cases o <;> simp [E_apply, row] <;> abel

/-- The commutator of two compatible transvections uses composition. -/
theorem root (o : Oriented a b c) (f g : A →+ A) :
    cm (E a f) (E b g) = E c (f.comp g) := by
  rw [cm_iff]
  apply AddEquiv.ext
  intro x
  cases o <;> simp [E_apply, row] <;> abel

#print axioms root

end MIPStar.ConnesModel

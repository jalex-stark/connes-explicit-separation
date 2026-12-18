module

public import Mathlib.Algebra.Group.Defs

@[expose] public section
/-! KAZHDAN.md §2. The six-shear relations are indexed by the ordered pairs
12, 13, 21, 23, 31, 32. There are no torsion relations in this certificate. -/

namespace MIPStar.Connes.RootSOS

/-- In the row for ij, return the indices of jk and ik in the same ordering. -/
def other : Fin 6 → Fin 6 × Fin 6
  | 0 => (3, 1)
  | 1 => (5, 0)
  | 2 => (1, 3)
  | 3 => (4, 2)
  | 4 => (0, 5)
  | 5 => (2, 4)

variable {G : Type*} [Group G]

/-- The relators use the group commutator in this order. -/
def comm (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- The three laws on each ordered triple before passing to signed powers. -/
structure Laws (R : G → G → Prop) (x y z : G) : Prop where
  ac : R (comm x z) 1
  bc : R (comm y z) 1
  ab : R (comm x y) z

/-- The same two centralities and four choices of exponents in the commutator law. -/
structure Signed (R : G → G → Prop) (x y z : G) : Prop extends Laws R x y z where
  pn : R (comm x y⁻¹) z⁻¹
  np : R (comm x⁻¹ y) z⁻¹
  nn : R (comm x⁻¹ y⁻¹) z

/-- Apply a three-variable predicate to every ordered triple of distinct coordinates. -/
def AllTriples (L : G → G → G → Prop) (u : Fin 6 → G) : Prop :=
  ∀ i, L (u i) (u (other i).1) (u (other i).2)

end MIPStar.Connes.RootSOS

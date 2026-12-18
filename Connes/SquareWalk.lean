module

public import Connes.SquarePerfect
public import Connes.CrownSolution

@[expose] public section
/-! SQUARES §2. The potential of a vertex is the inverse of the
prefix. A negative closing sign can be traversed in either direction. -/
namespace MIPStar.Connes.Square

open Crown
variable {G : Type} [Group G] {P t : G}

theorem close_forward (s : Solution G) (f : Bool) (h : P*t = if f then s.j else 1) :
    P⁻¹ * (1:G)⁻¹ = (if f then s.j else 1) * t := by
  let j := if f then s.j else 1
  have q : j*j = 1 := by cases f; exact one_mul _; exact s.involution
  have c : j*t = t*j := by cases f; exact (one_mul _).trans (mul_one _).symm; exact s.central _
  change P⁻¹ * (1:G)⁻¹ = j*t
  calc
    _ = P⁻¹ * (j*j) := by rw [q,inv_one]
    _ = P⁻¹ * ((P*t)*j) := by rw [h]
    _ = j*t := by rw [← mul_assoc,inv_mul_cancel_left,c]

theorem close_reverse (s : Solution G) (f : Bool) (h : P*t = if f then s.j else 1) :
    (1:G) * (P⁻¹)⁻¹ = (if f then s.j else 1) * t⁻¹ := by
  rw [← h,one_mul,inv_inv,mul_inv_cancel_right]

#print axioms close_forward
#print axioms close_reverse

end MIPStar.Connes.Square

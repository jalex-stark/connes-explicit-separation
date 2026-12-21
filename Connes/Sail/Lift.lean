import Connes.Sail.Pair

/-! The second translation follows the inverse shear in the rotated
direction. This realizes the new turn without any assumption that the
original solution group has an extra symmetry. -/
namespace MIPStar.Connes.Sail

noncomputable section

variable {G : Type} [Group G] {r t u p q : G}

structure Shear (r t u p q : G) : Prop where
  tri : r*r*r = 1
  rt : r*t*r⁻¹ = u
  rp : r*p*r⁻¹ = q
  up : u*p = p*u
  tp : t*p = p*t
  qp : q*p*q⁻¹ = u*p

namespace Shear

variable (h : Shear r t u p q)

include h

end Shear

namespace Sign

variable (s : Sign G)

def root (r : G) := s.pair (r⁻¹,r⁻¹) * s.turn

theorem square (e : r*r*r = 1) :
    s.root r * s.root r = s.pair (r,r) := by
  have a : r⁻¹ * r⁻¹ = r := by
    rw [← mul_inv_rev,eq_inv_of_mul_eq_one_left e,inv_inv]
  have b := s.swap (r⁻¹,r⁻¹)
  rw [inv_eq_of_mul_eq_one_right s.twice] at b
  calc
    _ = s.pair (r⁻¹,r⁻¹) * (s.turn * s.pair (r⁻¹,r⁻¹) * s.turn) := by
      simp only [root,mul_assoc]
    _ = _ := by rw [b,← map_mul]; exact congrArg s.pair (Prod.ext a a)

end Sign
end
end MIPStar.Connes.Sail

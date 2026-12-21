import Connes.Sail.Lift

/-! Two equivalent forms of the turn, used for incidence optimization. -/
namespace MIPStar.Connes.Sail

noncomputable section

variable {G : Type} [Group G] {r t u p q : G}

theorem circuit (e : q*q = r) (h : r*r*r = 1) : q*r*q*r = 1 := by
  rw [← e] at h ⊢
  simpa only [mul_assoc] using h

theorem pulse (e : q*q = r) (a : r*t*r⁻¹ = u) (b : q*t*q⁻¹ = p⁻¹) :
    q*p*q⁻¹*u = 1 := by
  have k : p = (q*t*q⁻¹)⁻¹ := by rw [b,inv_inv]
  rw [k,← a,← e]
  group

namespace Sign

variable (s : Sign G)

theorem cycle (h : r*r*r = 1) :
    s.root r * s.pair (r,r) * s.root r * s.pair (r,r) = 1 := by
  apply circuit (s.square h)
  rw [← map_mul,← map_mul]
  exact (congrArg s.pair (show (r,r)*(r,r)*(r,r) = 1 from Prod.ext h h)).trans (map_one _)

end Sign
end
end MIPStar.Connes.Sail

import Connes.Sail.Pulse
import Deprecated.Connes.Sail.Lift

/-! Declarations formerly in `Connes.Sail.Pulse` that no main theorem uses. -/

/-! Two equivalent forms of the turn, used for incidence optimization. -/
namespace MIPStar.Connes.Sail

noncomputable section

variable {G : Type} [Group G] {r t u p q : G}

namespace Sign

variable (s : Sign G)

theorem reflect (h : Shear r t u p q) :
    s.root r * s.pair (p,(last r t)⁻¹) * (s.root r)⁻¹ * s.pair (u,(wing r q)⁻¹) = 1 := by
  have a : s.pair (r,r) * s.pair (t,q⁻¹) * (s.pair (r,r))⁻¹ = s.pair (u,(wing r q)⁻¹) := by
    rw [← map_inv,← map_mul,← map_mul]
    apply congrArg s.pair
    refine Prod.ext h.rt ?_
    change r*q⁻¹*r⁻¹ = (wing r q)⁻¹
    simp [wing,mul_assoc]
  exact pulse (s.square h.tri) a (s.action h)

end Sign
end
end MIPStar.Connes.Sail

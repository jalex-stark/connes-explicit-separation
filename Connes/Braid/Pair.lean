module

public import Connes.Sail.Lift

@[expose] public section
/-! Abstract constraints required of two oppositely oriented
representations, before applying the row reduction. -/
namespace MIPStar.Connes.Braid

open ConnesSeven ConnesCrown

noncomputable section

variable {G H : Type} [Group G] [Group H]

/-- The action of the square root on pairs. -/
def flip (r : G) (p : G × G) : G × G := (ad r⁻¹ p.2, ad r⁻¹ p.1)

theorem swap (s : Sail.Sign G) (r : G) (p : G × G) :
    s.root r * s.pair p * (s.root r)⁻¹ = s.pair (flip r p) := by
  calc
    _ = s.pair (r⁻¹,r⁻¹) * (s.turn * s.pair p * s.turn⁻¹) * (s.pair (r⁻¹,r⁻¹))⁻¹ :=
      by simp only [Sail.Sign.root,mul_inv_rev,mul_assoc]
    _ = _ := by rw [s.swap,← map_inv,← map_mul,← map_mul]; rfl

theorem four_map (f : G →* H) {a r t y : G} (h : Four a r t y) :
    Four (f a) (f r) (f t) (f y) := by
  have e := h.1.map f
  simp only [map_ad] at e
  refine ⟨e,?_⟩
  have g := congrArg f h.2.eq
  simpa only [map_mul,map_pow] using! g

theorem four_prod {a r t y : G} {b s u z : H} (h : Four a r t y) (k : Four b s u z) :
    Four (a,b) (r,s) (t,u) (y,z) := by
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_⟩,p⟩ := h
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_⟩,q⟩ := k
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,Prod.ext p.eq q.eq⟩
  all_goals apply Prod.ext <;> assumption

/-- Inputs before selecting finite words. -/
structure Paired (s : Sail.Sign G) where
  a : G × G
  r : G
  t : G × G
  y : G × G
  four : Four a (r,r) t y
  square : y^3 * y^3 = 1
  odd : ad (ad (r,r) (ad y (ad y a))) (ad t (y^3)) * ad t (y^3) =
    (s.j,1) * (ad t (y^3) * ad (ad (r,r) (ad y (ad y a))) (ad t (y^3)))
  arrow : flip r a = ad y a
  step : flip r t = (ck t (ad (r,r) t))⁻¹

namespace Paired

variable {s : Sail.Sign G} (p : Paired s)

theorem cycle : p.r * p.r * p.r = 1 := by
  have e : p.r ^ 3 = 1 := congrArg Prod.fst p.four.1.r3
  rwa [pow_succ, pow_two] at e

theorem twist :
    s.root p.r * s.pair p.a * (s.root p.r)⁻¹ = s.pair (ad p.y p.a) := by
  rw [swap,p.arrow]

theorem travel :
    s.root p.r * s.pair p.t * (s.root p.r)⁻¹ =
      (s.pair (ck p.t (ad (p.r,p.r) p.t)))⁻¹ := by
  rw [swap,p.step,map_inv]

end Paired
end
end MIPStar.Connes.Braid

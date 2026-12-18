module

public import Connes.Braid.Record

@[expose] public section
/-! A second orientation of the two root subgroups. -/
namespace MIPStar.Connes.Twine

open ConnesSeven ConnesCrown
noncomputable section

variable {G : Type} [Group G]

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
  arrow : Braid.flip r (ad y a) = a⁻¹
  step : Braid.flip r t = (ck t (ad (r,r) t))⁻¹

namespace Paired

variable {s : Sail.Sign G} (p : Paired s)

theorem cycle : p.r * p.r * p.r = 1 := by
  have e : p.r ^ 3 = 1 := congrArg Prod.fst p.four.1.r3
  rwa [pow_succ, pow_two] at e

theorem twist :
    s.root p.r * s.pair (ad p.y p.a) * (s.root p.r)⁻¹ = (s.pair p.a)⁻¹ := by
  rw [Braid.swap,p.arrow,map_inv]

theorem travel :
    s.root p.r * s.pair p.t * (s.root p.r)⁻¹ =
      (s.pair (ck p.t (ad (p.r,p.r) p.t)))⁻¹ := by
  rw [Braid.swap,p.step,map_inv]

end Paired

variable {s : Sail.Sign G}

/-- A compact old solution with the required five coordinates. -/
theorem Paired.reduced (p : Paired s) :
    ∃ X : Fin 24 → G × G, Crest.Scheme Eq X (s.j,1) ∧ X 10 * X 10 = 1 ∧
      X 0 = p.a ∧ X 1 = (p.r,p.r) ∧ X 2 = p.t ∧ X 4 = ad p.y p.a ∧
      X 8 = ck p.t (ad (p.r,p.r) p.t) := by
  obtain ⟨X,h,hz,ha,hr,ht,hb,hp⟩ := Braid.concrete_rows p.four p.odd
  have hj : (s.j,(1:G)) ≠ 1 := fun e => s.nontrivial (congrArg Prod.fst e)
  have hi : (s.j,(1:G))*(s.j,1) = 1 := Prod.ext s.involution (one_mul _)
  have hc (v : G × G) : (s.j,1)*v = v*(s.j,1) :=
    Prod.ext (s.central _) ((one_mul _).trans (mul_one _).symm)
  let t : Crown.Solution (G × G) := ⟨(s.j,1),X,hj,hi,hc,h.walks⟩
  refine ⟨Crest.reduce X,Crest.compress t,?_,ha,hr,ht,hb,hp⟩
  change X 12 * X 12 = 1
  rw [hz,p.square]

end
end MIPStar.Connes.Twine

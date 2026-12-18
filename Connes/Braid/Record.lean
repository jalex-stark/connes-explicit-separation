module

public import Connes.Braid.Pair

@[expose] public section
/-! A specialization of Arch.Concrete retaining the four visible
input letters and the first shear commutator as well as the lamp. -/
namespace MIPStar.Connes.Braid

open Crown ConnesSeven ConnesCrown
noncomputable section

variable {G : Type} [Group G] {a r t y j : G}

private theorem cback (g : Four a r t y) : ad y⁻¹ a = ad y (ad y a) := by
  have h := (ConnesCrown.cube g).1.eq
  unfold ad
  calc
    _ = y⁻¹ * (a * y^3) * (y⁻¹)^2 := by group
    _ = _ := by rw [← h]; group; rw [zpow_two]

private theorem hback (g : Four a r t y) :
    ad y⁻¹ (ck a (ad y a)) = ck (ad y (ad y a)) a := by
  rw [← cback g]
  unfold ck ad
  group

private theorem trivial_ck {x z : G} (h : x*z = z*x) : ck x z = 1 :=
  by rw [ck,h,mul_inv_cancel]

/-- Realize all 41 rows simultaneously, including the ancillary names. -/
theorem concrete_rows (g : Four a r t y)
    (h : ad (ad r (ad y (ad y a))) (ad t (y^3)) * ad t (y^3) =
      j * (ad t (y^3) * ad (ad r (ad y (ad y a))) (ad t (y^3)))) :
    ∃ X : Fin 27 → G, Rows Eq X j ∧ X 12 = y^3 ∧ X 0 = a ∧ X 1 = r ∧
      X 2 = t ∧ X 4 = ad y a ∧ X 10 = ck t (ad r t) := by
  let b := ad y a
  let c := ad y b
  let d := ad r c
  let e := ad r⁻¹ c
  let u := ad r t
  let v := ad r⁻¹ t
  let p := ck t u
  let q := ck u v
  let z := y^3
  let n := ck a b
  let m := ck c a
  let w := ck b d
  let l := ad t z
  let f := ad t d
  let i := a^3
  let X : Fin 27 → G := ![a,r,t,y,b,c,d,e,u,v,p,q,z,n,m,w,l,f,ad d l,i,
    i*i,b*a,u*t,v*u,p*q,w*m,d*b]
  have k := g.1
  refine ⟨X,⟨rfl,rfl,rfl,trivial_ck (ConnesCrown.cube g).1.eq,trivial_ck (ConnesCrown.cube g).2.eq,
    rfl,rfl,rfl,rfl,rfl,rfl,?_,k.r3,trivial_ck k.ra,trivial_ck k.rb,trivial_ck k.cd,
    rfl,rfl,trivial_ck k.ab_a,trivial_ck k.ab_b,rfl,rfl,rfl,rfl,rfl,k.qp,
    trivial_ck k.tp,trivial_ck k.up,trivial_ck k.ta,trivial_ck k.tb,trivial_ck k.tc,
    trivial_ck k.te,rfl,hback g,rfl,rfl,rfl,k.move.symm,rfl,rfl,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change (a^3*a^3)^3*a = 1
    rw [← pow_two,← pow_mul,← pow_mul,← pow_succ]
    exact k.a19
  · change ck (ad d l) l = j
    change ad d l * l = j * (l * ad d l) at h
    rw [ck,h,mul_inv_cancel_right]

variable {s : Sail.Sign G}

/-- A compact old solution with the required five coordinates. -/
theorem Paired.reduced (p : Paired s) :
    ∃ X : Fin 24 → G × G, Crest.Scheme Eq X (s.j,1) ∧ X 10 * X 10 = 1 ∧
      X 0 = p.a ∧ X 1 = (p.r,p.r) ∧ X 2 = p.t ∧ X 4 = ad p.y p.a ∧
      X 8 = ck p.t (ad (p.r,p.r) p.t) := by
  obtain ⟨X,h,hz,ha,hr,ht,hb,hp⟩ := concrete_rows p.four p.odd
  have hj : (s.j,(1:G)) ≠ 1 := fun e => s.nontrivial (congrArg Prod.fst e)
  have hi : (s.j,(1:G))*(s.j,1) = 1 := Prod.ext s.involution (one_mul _)
  have hc (v : G × G) : (s.j,1)*v = v*(s.j,1) :=
    Prod.ext (s.central _) ((one_mul _).trans (mul_one _).symm)
  let t : Crown.Solution (G × G) := ⟨(s.j,1),X,hj,hi,hc,h.walks⟩
  refine ⟨Crest.reduce X,Crest.compress t,?_,ha,hr,ht,hb,hp⟩
  change X 12 * X 12 = 1
  rw [hz,p.square]

end
end MIPStar.Connes.Braid

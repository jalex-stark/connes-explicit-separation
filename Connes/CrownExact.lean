module

public import Connes.CrownCycle
public import Connes.CrownModel

@[expose] public section
/-! CROWN §1. Exact rows in an arbitrary group with the unsigned
geometry and the two anticommuting translated lamps. -/
namespace MIPStar.Connes.Crown

open ConnesSeven ConnesCrown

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
theorem exact_rows (g : Four a r t y)
    (h : ad (ad r (ad y (ad y a))) (ad t (y^3)) * ad t (y^3) =
      j * (ad t (y^3) * ad (ad r (ad y (ad y a))) (ad t (y^3)))) :
    ∃ X : Fin 27 → G, Rows Eq X j := by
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
  refine ⟨X,rfl,rfl,rfl,trivial_ck (ConnesCrown.cube g).1.eq,trivial_ck (ConnesCrown.cube g).2.eq,
    rfl,rfl,rfl,rfl,rfl,rfl,?_,k.r3,trivial_ck k.ra,trivial_ck k.rb,trivial_ck k.cd,
    rfl,rfl,trivial_ck k.ab_a,trivial_ck k.ab_b,rfl,rfl,rfl,rfl,rfl,k.qp,
    trivial_ck k.tp,trivial_ck k.up,trivial_ck k.ta,trivial_ck k.tb,trivial_ck k.tc,
    trivial_ck k.te,rfl,hback g,rfl,rfl,rfl,k.move.symm,rfl,rfl,?_⟩
  · change (a^3*a^3)^3*a = 1
    rw [← pow_two,← pow_mul,← pow_mul,← pow_succ]
    exact k.a19
  · change ck (ad d l) l = j
    change ad d l * l = j * (l * ad d l) at h
    rw [ck,h,mul_inv_cancel_right]

#print axioms exact_rows

end MIPStar.Connes.Crown

module

public import Connes.CrestProgram

@[expose] public section
/-! CREST §1. The root, chord and rotation identities in a group,
independently of any matrix approximation. -/
namespace MIPStar.Connes.Crest

variable {G : Type} [Group G] {a r z i k b n m p q t u v c e : G}

theorem commutes (h : a*b*a⁻¹*b⁻¹ = 1) : Commute a b := by
  rw [mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at h
  exact h

theorem loop (h : Commute a b) : a*b*a⁻¹*b⁻¹ = 1 := by
  rw [h.eq,mul_inv_cancel_right,mul_inv_cancel]

theorem rthree (h : r*r*r = 1) : r^3 = 1 := by rwa [pow_succ,pow_two]

theorem nineteen (ha : a*a*a*i⁻¹ = 1) (hi : i*i*k⁻¹ = 1)
    (hk : k*k*k*a = 1) : a ^ 19 = 1 := by
  rw [mul_inv_eq_one] at ha hi
  rw [← hi,← ha,← pow_two,← pow_succ,← pow_two,← pow_two,← pow_succ,← pow_mul,
    ← pow_mul,← pow_succ] at hk
  exact hk

theorem cube (h : Commute r a) (hr : r^3 = 1) (ha : a^19 = 1) :
    (r*(a^6)⁻¹)^3 = a := by
  rw [((h.pow_right 6).inv_right).mul_pow,hr,one_mul,inv_pow,← pow_mul]
  symm
  rw [eq_inv_iff_mul_eq_one,← pow_succ']
  exact ha

theorem backrotate (h : Commute r a) (hi : a*a*a*i⁻¹ = 1) :
    i*i*(r*(a^6)⁻¹)*r⁻¹ = 1 := by
  rw [mul_inv_eq_one,← pow_two,← pow_succ] at hi
  rw [← hi,← pow_two,← pow_mul,← mul_assoc,← (h.pow_right 6).eq,mul_inv_cancel_right,
    mul_inv_cancel]

theorem across (h : b*a*m⁻¹ = 1) (f : a*b*m⁻¹*n⁻¹ = 1) :
    n⁻¹*a*(b*a*b⁻¹)⁻¹ = 1 := by
  rw [mul_inv_eq_one] at h f
  rw [← h] at f
  rw [← f]
  group

theorem next (hr : r^3 = 1) (hu : r*t*r⁻¹*u⁻¹ = 1) (hv : r⁻¹*t*r*v⁻¹ = 1)
    (ho : u*t*m⁻¹ = 1) (hp : t*u*m⁻¹*p⁻¹ = 1)
    (hs : v*u*k⁻¹ = 1) (hq : u*v*k⁻¹*q⁻¹ = 1) :
    r*p*r⁻¹*q⁻¹ = 1 := by
  rw [mul_inv_eq_one] at hu hv ho hp hs hq
  have h : r*r = r⁻¹ := by rwa [eq_inv_iff_mul_eq_one,← pow_two,← pow_succ]
  have g : r*u*r⁻¹ = v := by
    rw [← hu,← hv,show r*(r*t*r⁻¹)*r⁻¹ = (r*r)*t*(r*r)⁻¹ by group,h,inv_inv]
  rw [← hp,← ho,← hq,← hs]
  rw [show r*(t*u*(u*t)⁻¹)*r⁻¹ =
      (r*t*r⁻¹)*(r*u*r⁻¹)*((r*u*r⁻¹)*(r*t*r⁻¹))⁻¹ by group,g,hu,mul_inv_cancel]

theorem compressed (hu : r*t*r⁻¹*u⁻¹ = 1) (he : r⁻¹*c*r*e⁻¹ = 1)
    (f : t*e*t⁻¹*e⁻¹ = 1) : u*c*u⁻¹*c⁻¹ = 1 := by
  rw [mul_inv_eq_one] at hu he
  rw [← he] at f
  rw [← hu,show r*t*r⁻¹*c*(r*t*r⁻¹)⁻¹*c⁻¹ =
    r*(t*(r⁻¹*c*r)*t⁻¹*(r⁻¹*c*r)⁻¹)*r⁻¹ by group,f,mul_one,mul_inv_cancel]

theorem rotated (h : p*q*m⁻¹ = 1) (f : q*p*m⁻¹*u⁻¹ = 1) :
    q*p*q⁻¹*(u*p)⁻¹ = 1 := by
  rw [mul_inv_eq_one] at h f
  rw [← h] at f
  rw [← f]
  group

theorem root_eq (X : Fin 27 → G) : reduce X 17 = X 1 * (X 0 ^ 6)⁻¹ := by
  change X 1*(X 0)⁻¹*(X 0)⁻¹*(X 0)⁻¹*(X 0)⁻¹*(X 0)⁻¹*(X 0)⁻¹ = _
  simp only [pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc]

#print axioms cube
#print axioms next
#print axioms across

end MIPStar.Connes.Crest

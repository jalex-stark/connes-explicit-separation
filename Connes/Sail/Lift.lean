module

public import Connes.Sail.Pair

@[expose] public section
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

def last (r t : G) := r⁻¹*t*r

def wing (r q : G) := r*q*r⁻¹

namespace Shear

variable (h : Shear r t u p q)

include h
theorem ru : r*u*r⁻¹ = last r t := by
  have a : r*r = r⁻¹ := eq_inv_of_mul_eq_one_left h.tri
  rw [← h.rt,last]
  calc
    _ = r*r*t*(r*r)⁻¹ := by group
    _ = _ := by rw [a,inv_inv]

theorem vq : last r t * q = q * last r t := by
  have e := congrArg (MulAut.conj r) h.up
  simpa only [map_mul,MulAut.conj_apply,h.ru,h.rp] using e

theorem vw : last r t * wing r q = wing r q * last r t := by
  have e := congrArg (MulAut.conj r) h.tp
  simp only [map_mul,MulAut.conj_apply,h.rt,h.rp] at e
  have a := congrArg (MulAut.conj r) e
  simpa only [map_mul,MulAut.conj_apply,h.ru,wing] using a

theorem commute : (wing r q)⁻¹ * (last r t)⁻¹ = (last r t)⁻¹ * (wing r q)⁻¹ := by
  simpa only [mul_inv_rev] using congrArg Inv.inv h.vw

theorem slide :
    q⁻¹ * (wing r q)⁻¹ * q = (wing r q)⁻¹ * (last r t)⁻¹ := by
  have e := congrArg (MulAut.conj r) h.qp
  simp only [map_mul,map_inv,MulAut.conj_apply,h.ru,h.rp] at e
  have a : wing r q * q * (wing r q)⁻¹ = q * last r t := e.trans h.vq
  calc
    _ = (q⁻¹ * (wing r q)⁻¹ * q) * last r t * (last r t)⁻¹ := by group
    _ = _ := by rw [mul_assoc _ q,← a]; group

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

theorem action (h : Shear r t u p q) :
    s.root r * s.pair (t,q⁻¹) * (s.root r)⁻¹ =
        (s.pair (p,(last r t)⁻¹))⁻¹ := by
  have a : r⁻¹ * q⁻¹ * (r⁻¹)⁻¹ = p⁻¹ := by rw [← h.rp]; group
  calc
    _ = s.pair (r⁻¹,r⁻¹) * (s.turn * s.pair (t,q⁻¹) * s.turn⁻¹) * (s.pair (r⁻¹,r⁻¹))⁻¹ :=
      by simp only [root,mul_inv_rev,mul_assoc]
    _ = _ := by
      rw [s.swap,← map_inv,← map_mul,← map_mul,← map_inv]
      apply congrArg s.pair
      exact Prod.ext a (by
        change r⁻¹ * t * (r⁻¹)⁻¹ = ((last r t)⁻¹)⁻¹
        rw [last,inv_inv,inv_inv])

end Sign
end
end MIPStar.Connes.Sail

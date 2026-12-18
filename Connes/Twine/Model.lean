module

public import Connes.Braid.Model
public import Connes.Twine.Pair

@[expose] public section
/-! Reverse the sign of the two root coordinates in the second factor,
preserving the entire shear action. This gives a different cycle spelling. -/
namespace MIPStar.Connes.Twine

open ConnesCrown ConnesModel ConnesSeven ConnesRel ConnesLamp
open Braid (Source sign full back dual)
noncomputable section

def reflect : Aut where
  toFun x := (x.1,x.2.1,-x.2.2)
  invFun x := (x.1,x.2.1,-x.2.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_comm]

def mu : Aut →* Aut := (MulAut.conj reflect).toMonoidHom

theorem on_a : mu a0 = a0⁻¹ := by
  change ad reflect a0 = a0⁻¹
  rw [ad,mul_inv_eq_iff_eq_mul,a0,Braid.e_inv]
  apply AddEquiv.ext
  intro x
  simp [reflect,AutComposition.mul_apply,E_apply,row,trn_zero]

theorem on_b : mu b0 = b0⁻¹ := by
  change ad reflect b0 = b0⁻¹
  rw [ad,mul_inv_eq_iff_eq_mul,b0,Braid.e_inv]
  apply AddEquiv.ext
  intro x
  simp [reflect,AutComposition.mul_apply,E_apply,row,trn_zero,add_comm]

theorem on_action (u : AddAut Z) : mu (subst19 u) = subst19 u := by
  change ad reflect _ = _
  rw [ad,mul_inv_eq_iff_eq_mul]
  exact AddEquiv.ext fun _ => rfl

theorem right_four : Four b0⁻¹ r0 dual (mu back) := by
  have e := Braid.four_map mu Braid.dual_four
  rw [on_b,r0,on_action,Braid.dual,map_inv,on_action] at e
  exact e

theorem right_arrow : ad (mu back) b0⁻¹ = a0⁻¹ := by
  rw [← on_b,← map_ad,Braid.back_b,on_a]

theorem right_cycle : Braid.act (mu back) ^ 3 = 1 := by
  rw [← map_pow,← map_pow,Braid.back_cube,map_one,map_one]

private theorem shear : ck t0 (ad r0 t0) = subst19 (sigma .r13) := by
  have e : ad r0 t0 = subst19 (sigma .r23) := by
    rw [r0,t0,← map_ad]
    rfl
  rw [e,t0,← map_ck,ck_cm,sigma,sigma,ConnesModel.root .o123]
  rfl

private theorem shear_prev : ad r0⁻¹ t0 = subst19 (sigma .r31) := by
  rw [r0,t0,← map_inv,← map_ad]
  rfl

local notation "ρ" => Braid.act

def pair : Paired sign where
  a := (ρ a0,ρ (b0⁻¹))
  r := ρ r0
  t := (ρ t0,ρ dual)
  y := (full,ρ (mu back))
  four := Braid.four_prod Braid.four_left_model (Braid.four_map ρ right_four)
  square := by
    apply Prod.ext
    · apply Subtype.ext
      change rider ^ 3 * rider ^ 3 = 1
      rw [rider_cube,lamp_order]
    · change ρ (mu back) ^ 3 * ρ (mu back) ^ 3 = 1
      rw [right_cycle,one_mul]
  odd := by
    apply Prod.ext
    · apply Subtype.ext
      change ad (ad (embed r0) (ad rider (ad rider (embed a0)))) (ad (embed t0) (rider^3)) *
          ad (embed t0) (rider^3) =
        J * (ad (embed t0) (rider^3) *
          ad (ad (embed r0) (ad rider (ad rider (embed a0)))) (ad (embed t0) (rider^3)))
      rw [ride_a,ride_b]
      exact odd_pair
    · simp [ad,right_cycle]
  arrow := by
    apply Prod.ext
    · change ad (ρ r0)⁻¹ (ad (ρ (mu back)) (ρ (b0⁻¹))) = (ρ a0)⁻¹
      rw [← map_inv,← map_ad,right_arrow,← map_ad,← map_inv]
      apply congrArg Braid.act
      rw [ad,mul_inv_eq_iff_eq_mul]
      exact (show Commute _ _ from ConnesCrown.geometry.ra).inv_left.inv_right.eq
    · change ad (ρ r0)⁻¹ (ad full (ρ a0)) = (ρ (b0⁻¹))⁻¹
      rw [map_inv,inv_inv]
      apply Subtype.ext
      change ad (embed r0)⁻¹ (ad rider (embed a0)) = embed b0
      rw [ride_a,← map_inv,← map_ad]
      apply congrArg embed
      rw [ad,mul_inv_eq_iff_eq_mul]
      exact (show Commute _ _ from ConnesCrown.geometry.rb).inv_left.eq
  step := by
    apply Prod.ext
    · change ad (ρ r0)⁻¹ (ρ dual) = (ck (ρ t0) (ad (ρ r0) (ρ t0)))⁻¹
      rw [← map_inv,← map_ad,← map_ad,← map_ck,shear,Braid.dual_v,map_inv]
    · change ad (ρ r0)⁻¹ (ρ t0) = (ck (ρ dual) (ad (ρ r0) (ρ dual)))⁻¹
      rw [← map_inv,← map_ad,← map_ad,← map_ck,Braid.dual_p,shear_prev,map_inv,inv_inv]

#print axioms pair

end
end MIPStar.Connes.Twine

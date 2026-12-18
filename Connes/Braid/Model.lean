module

public import Connes.Braid.Pair
public import Connes.Braid.Dual

@[expose] public section
/-! The marked group and the signed dual representation in the
same centralizer. The first coordinate has the original lamp. -/
namespace MIPStar.Connes.Braid

open ConnesCrown ConnesModel ConnesSeven ConnesRel ConnesLamp
noncomputable section

abbrev Source := Subgroup.centralizer ({J} : Set Ambient)

/-- The central lamp sign. -/
def sign : Sail.Sign Source where
  j := ⟨J,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  nontrivial h := model.nontrivial (congrArg Subtype.val h)
  involution := Subtype.ext model.involution
  central x := Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.prop).symm

/-- The acting group commutes with this sign throughout. -/
def act : Aut →* Source where
  toFun g := ⟨embed g,Subgroup.mem_centralizer_singleton_iff.mpr (reg_sign g)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)

def full : Source := ⟨rider,Subgroup.mem_centralizer_singleton_iff.mpr model.centralY.eq⟩

theorem inherit_four {G : Type} [Group G] (S : Subgroup G) (x r t y : S)
    (e : Four x.val r.val t.val y.val) : Four x r t y := by
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_⟩,z⟩ := e
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  all_goals first | exact Subtype.ext z.eq | apply Subtype.ext; assumption

theorem four_left_model : Four (act a0) (act r0) (act t0) full :=
  inherit_four _ _ _ _ _ model.laws

private theorem shear : ck t0 (ad r0 t0) = subst19 (sigma .r13) := by
  have e : ad r0 t0 = subst19 (sigma .r23) := by
    rw [r0,t0,← map_ad]
    rfl
  rw [e,t0,← map_ck,ck_cm,sigma,sigma,ConnesModel.root .o123]
  rfl

private theorem shear_prev : ad r0⁻¹ t0 = subst19 (sigma .r31) := by
  rw [r0,t0,← map_inv,← map_ad]
  rfl

/-- The two components at once. Neither coordinate alone is
required to interchange both root letters and shears. -/
def pair : Paired sign where
  a := (act a0,act b0)
  r := act r0
  t := (act t0,act dual)
  y := (full,act back)
  four := four_prod four_left_model (four_map act dual_four)
  square := by
    apply Prod.ext
    · apply Subtype.ext
      change rider ^ 3 * rider ^ 3 = 1
      rw [rider_cube,lamp_order]
    · change act back ^ 3 * act back ^ 3 = 1
      rw [← map_pow,back_cube,map_one,one_mul]
  odd := by
    apply Prod.ext
    · apply Subtype.ext
      change ad (ad (embed r0) (ad rider (ad rider (embed a0)))) (ad (embed t0) (rider^3)) *
          ad (embed t0) (rider^3) =
        J * (ad (embed t0) (rider^3) *
          ad (ad (embed r0) (ad rider (ad rider (embed a0)))) (ad (embed t0) (rider^3)))
      rw [ride_a,ride_b]
      exact odd_pair
    · have e : act back ^ 3 = 1 := by rw [← map_pow,back_cube,map_one]
      simp [ad,e]
  arrow := by
    apply Prod.ext
    · change ad (act r0)⁻¹ (act b0) = ad full (act a0)
      apply Subtype.ext
      change ad (embed r0)⁻¹ (embed b0) = ad rider (embed a0)
      rw [ride_a,← map_inv,← map_ad]
      apply congrArg embed
      rw [ad,mul_inv_eq_iff_eq_mul]
      exact (show Commute _ _ from ConnesCrown.geometry.rb).inv_left.eq
    · change ad (act r0)⁻¹ (act a0) = ad (act back) (act b0)
      rw [← map_inv,← map_ad,← map_ad,back_b]
      apply congrArg act
      exact mul_inv_eq_iff_eq_mul.mpr
        (show Commute _ _ from ConnesCrown.geometry.ra).inv_left.eq
  step := by
    apply Prod.ext
    · change ad (act r0)⁻¹ (act dual) = (ck (act t0) (ad (act r0) (act t0)))⁻¹
      rw [← map_inv,← map_ad,← map_ad,← map_ck,shear,dual_v,map_inv]
    · change ad (act r0)⁻¹ (act t0) = (ck (act dual) (ad (act r0) (act dual)))⁻¹
      rw [← map_inv,← map_ad,← map_ad,← map_ck,dual_p,shear_prev,map_inv,inv_inv]

#print axioms pair

end
end MIPStar.Connes.Braid

module

public import Connes.CrownTurn
public import Connes.Lamp

@[expose] public section
/-! The four signed letters as actual permutations, CROWN.md §1.
Combining the two order constraints also gives the three-letter model.
The sign commutes with every generator and is not the identity. -/
namespace MIPStar.ConnesCrown

open ConnesSeven ConnesLamp Equiv
open scoped Classical
noncomputable section

variable {G H : Type} [Group G] [Group H]

theorem Core.map {a b c r t : G} (h : Core a b c r t) (f : G →* H) :
    Core (f a) (f b) (f c) (f r) (f t) := by
  cases h
  constructor <;> simp only [← map_ck, ← map_ad, ← map_inv, ← map_mul]
  all_goals apply congrArg f; assumption

theorem Geometry.map {a b c r t : G} (h : Geometry a b c r t) (f : G →* H) :
    Geometry (f a) (f b) (f c) (f r) (f t) := by
  refine ⟨h.toCore.map f, ?_, ?_, ?_⟩
  · rw [← map_pow, h.a19, map_one]
  · rw [← map_pow, h.r3, map_one]
  · rw [← map_mul, h.ra, map_mul]

/-- All subsets of the coefficient module are allowed as labels. -/
abbrev Label := Col → Prop
/-- The carrier of the signed permutation realization. -/
abbrev World := Point Aut Label
/-- The ambient permutation group. -/
abbrev Ambient := Perm World

/-- Action on predicates by inverse image of the inverse map. -/
def labels : Aut →* Perm Label where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ x)
      invFun := fun f x => f (g x)
      left_inv := by intro f; funext x; simp [AutComposition.inv_apply_self]
      right_inv := by intro f; funext x; simp [AutComposition.apply_inv_self] }
  map_one' := by apply Equiv.ext; intro f; funext x; simp
  map_mul' g h := by
    apply Equiv.ext
    intro f
    funext x
    change f ((g*h)⁻¹ x) = f (h⁻¹ (g⁻¹ x))
    rw [mul_inv_rev, AutComposition.mul_apply]

theorem fixes (g : Aut) (h : ∀ v, protectedCol (g v) ↔ protectedCol v) :
    labels g protectedCol = protectedCol := by
  funext x
  change protectedCol (g⁻¹ x) = protectedCol x
  have e := h (g⁻¹ x)
  rw [AutComposition.apply_inv_self] at e
  exact propext e.symm

theorem moved :
    labels (ad r0 c0) (labels t0 protectedCol) ≠ labels t0 protectedCol := by
  intro h
  let g := ad t0⁻¹ (ad r0 c0)
  have e : labels g protectedCol = protectedCol := by
    rw [show g = t0⁻¹ * (ad r0 c0) * t0 by unfold g; rw [ad, inv_inv],
      map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, h, ← Perm.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, Perm.one_apply]
  have u := congrFun e (g probe19)
  change protectedCol (g⁻¹ (g probe19)) = protectedCol (g probe19) at u
  rw [AutComposition.inv_apply_self] at u
  exact probe_change (u.mp protected_probe)

local instance flagOrder : LinearOrder Label := linearOrderOfSTO WellOrderingRel

/-- Left translation on the coordinate of the acting group. -/
abbrev embed := reg Aut Label
/-- The lamp at the protected label. -/
def lamp : Ambient := light labels protectedCol
/-- The signed generator y, the rotation followed in the product by the lamp. -/
def rider : Ambient := embed pace * lamp
/-- Central element relative to our generators. -/
abbrev J : Ambient := ConnesLamp.sign Aut Label

theorem lamp_fixed (g : Aut) (h : labels g protectedCol = protectedCol) :
    Commute (embed g) lamp := by
  have e := covariant labels g protectedCol
  rw [h, ad] at e
  exact mul_inv_eq_iff_eq_mul.mp e

theorem lamp_order : lamp * lamp = 1 := light_sq _ _

theorem rider_cube : rider ^ 3 = lamp := by
  rw [rider, (lamp_fixed pace (fixes _ keep_pace)).mul_pow, ← map_pow,
    pace3, map_one, one_mul, pow_succ, pow_two, lamp_order, one_mul]

private theorem ride {a b : Aut} (ha : labels a protectedCol = protectedCol)
    (he : ad pace a = b) : ad rider (embed a) = embed b := by
  have eq := (lamp_fixed a ha).symm.eq
  rw [rider, ad, mul_inv_rev, mul_assoc (embed pace) lamp, eq,
    ← mul_assoc (embed pace), ← mul_assoc, mul_inv_cancel_right, ← map_mul,
    ← map_inv, ← map_mul, ← he]
  rfl

theorem ride_a : ad rider (embed a0) = embed b0 := ride (fixes _ keep_a) pace_a

theorem ride_b : ad rider (embed b0) = embed c0 := by
  apply ride _ pace_b
  rw [← pace_a, ad, map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply]
  have e := fixes pace keep_pace
  have e' : (labels pace)⁻¹ protectedCol = protectedCol := by
    exact (inv_smul_eq_iff.mpr e.symm : (labels pace)⁻¹ • protectedCol = protectedCol)
  rw [e', fixes _ keep_a, e]

/-- Concrete unsigned solution. -/
theorem realization : Four (embed a0) (embed r0) (embed t0) rider := by
  constructor
  · rw [ride_a, ride_b]
    exact geometry.map embed
  · rw [rider_cube]
    exact (lamp_fixed r0 (fixes _ keep_r)).symm.mul_right
      (lamp_fixed a0 (fixes _ keep_a)).symm

/-- The marked square has the central sign. -/
theorem odd : mark (embed a0) (embed r0) (embed t0) rider ^ 2 = J := by
  rw [mark, ride_a, ride_b, rider_cube, lamp, ← map_ad, embed, covariant]
  exact ConnesLamp.marked labels _ _ moved

/-- The shorter cycle program uses the two anticommuting lamp labels directly. -/
theorem odd_pair :
    let l := ad (embed t0) (rider^3)
    let d := ad (embed r0) (embed c0)
    ad d l * l = J * (l * ad d l) := by
  dsimp only
  rw [rider_cube, lamp, ← map_ad, embed, covariant, covariant]
  exact light_anti labels moved

/-- Include exactly the centrality needed for restriction of the regular model. -/
structure Model (j a r t y : G) : Prop where
  laws : Four a r t y
  endrow : mark a r t y ^ 2 = j
  centralA : Commute a j
  centralR : Commute r j
  centralT : Commute t j
  centralY : Commute y j
  involution : j * j = 1
  nontrivial : j ≠ 1

/-- Concrete realization, with no internality or spectral-gap assumption. -/
theorem model : Model J (embed a0) (embed r0) (embed t0) rider := by
  have k : Commute (embed pace) J := reg_sign _
  exact ⟨realization, odd, reg_sign _, reg_sign _, reg_sign _,
    k.mul_left (light_sign labels protectedCol), sign_sq _ _, sign_ne _⟩

/-- A three-generator signed solution in the same group. -/
theorem three_model :
    ∃ s t y : Ambient, Three s t y ∧ mark (s^3) (s^19) t y ^ 2 = J :=
  (signed J).mp ⟨_,_,_,_,realization,odd⟩

#print axioms realization
#print axioms odd
#print axioms odd_pair
#print axioms model
#print axioms three_model

end
end MIPStar.ConnesCrown

import Connes.HalfGap.Base

/-! costlinden.tex. The role bit at a site of the quadratic word. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset
open scoped Classical
set_option maxHeartbeats 800000

abbrev Bit := ZMod 2

abbrev Color := Fin 7 → Bit

abbrev Position (J : Type) := Color × Bit × J
variable {D J : Type} [Fintype D]

/-- A permutation interchanges a subset and its complement. -/
theorem balance (p : D → Prop) [DecidablePred p] (e : D ≃ D)
    (h : ∀ i, p (e i) ↔ ¬p i) :
    2*(univ.filter p).card = Fintype.card D := by
  have a : univ.filter p = (univ.filter fun i => ¬p i).image e := by
    ext x
    obtain ⟨i,rfl⟩ := e.surjective x
    simp [e.injective.eq_iff,h]
  have k := congrArg Finset.card a
  rw [card_image_of_injective _ e.injective] at k
  have t := card_filter_add_card_filter_not (s:=univ) p
  rw [card_univ,← k] at t
  omega
variable (a : D ≃ Position J)

/-- Role X is zero and Y is one. Only eight bits of the site matter. -/
def role (c : Color) (i : D) : Bit := (∑ j, c j * (a i).1 j) + (a i).2.1

/-- At any fixed color half the sites use each role. -/
theorem role_balance (c : Color) (v : Bit) :
    2*(univ.filter fun i => role a c i = v).card = Fintype.card D := by
  let e : Position J ≃ Position J :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _))
  refine balance _ (a.trans (e.trans a.symm)) fun i => ?_
  have flip : ∀ x y z : Bit, x + (y+1) = z ↔ x+y ≠ z := by decide +kernel
  simp [role,e,flip]

omit [Fintype D] in
/-- Translating a position by a unit vector in the first seven bits. -/
lemma role_flip (j : Fin 7) (c : Color) (i : D) :
    role a c (a.symm ((a i).1+Pi.single j 1,(a i).2)) = role a c i + c j := by
  simp [role,Pi.single_apply,mul_add,sum_add_distrib]
  ring

lemma neg_shift (u v x y : Bit) (h : x ≠ y) :
    ((¬u+x ≠ v+y) ↔ ¬¬u ≠ v) := by
  have bit (z : Bit) : z = 0 ∨ z = 1 := (by decide : ∀ w : Bit, w = 0 ∨ w = 1) z
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> try contradiction
  all_goals rcases bit u with rfl|rfl <;> rcases bit v with rfl|rfl <;> decide

/-- If the two colors differ, exactly half of the sites select a comparison. -/
theorem selection {c b : Color} (ne : c ≠ b) :
    2*(univ.filter fun i => ¬ role a c i ≠ role a b i).card = Fintype.card D := by
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ b j := Function.ne_iff.mp ne
  let t : Color := Pi.single j 1
  let e : Position J ≃ Position J :=
    Equiv.prodCongr (Equiv.addRight t) (Equiv.refl _)
  refine balance _ (a.trans (e.trans a.symm)) fun i => ?_
  have e₁ : role a c ((a.trans (e.trans a.symm)) i) = role a c i + c j :=
    role_flip a j c i
  have e₂ : role a b ((a.trans (e.trans a.symm)) i) = role a b i + b j :=
    role_flip a j b i
  simp only [e₁,e₂]
  exact neg_shift (role a c i) (role a b i) (c j) (b j) hj

end MIPStar.GapFormal.HalfGap
end

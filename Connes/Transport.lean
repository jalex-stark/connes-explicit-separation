module

public import Connes.RelSpec
public import Mathlib.Tactic.MkIffOfInductiveProp

@[expose] public section
/-! The normalization test is a universal implication between equations.
It is preserved by taking subgroups, without any finite generation or
analytic assumption. -/
namespace MIPStar.ConnesRel

mk_iff_of_inductive_prop MIPStar.ConnesRel.Piece piece_iff
mk_iff_of_inductive_prop MIPStar.ConnesRel.Shear shear_iff
mk_iff_of_inductive_prop MIPStar.ConnesRel.Presentation presentation_iff

variable {G H : Type*} [Group G] [Group H]
variable (f : G →* H) (hf : Function.Injective f)

include hf in
theorem piece_map (A B C : L → G) (s : Pair → G) :
    Piece (f ∘ A) (f ∘ B) (f ∘ C) (f ∘ s) ↔ Piece A B C s := by
  simp only [piece_iff, cm, MulAut.conj_apply, signed, rhs, twist, Function.comp_apply]
  conv_rhs => simp only [← hf.eq_iff]
  simp only [map_pow, map_mul, map_one, map_inv, apply_ite f]

include hf in
theorem shear_map (a b c : G) :
    Shear (f a) (f b) (f c) ↔ Shear a b c := by
  simp only [shear_iff, cm]
  conv_rhs => simp only [← hf.eq_iff]
  simp only [map_mul, map_one, map_inv]

include hf in
/-- Reflection and preservation of all the presentation relations. -/
theorem presentation_map (x : Pair → L → G) (s : Pair → G) :
    Presentation (fun r => f ∘ x r) (f ∘ s) ↔ Presentation x s := by
  have t (u v : G) : (f u * (f v)⁻¹ * f u)^4 = 1 ↔ (u * v⁻¹ * u)^4 = 1 := by
    conv_rhs => rw [← hf.eq_iff]
    simp only [map_pow, map_mul, map_one, map_inv]
  simp only [presentation_iff, piece_map f hf, Function.comp_apply, shear_map f hf, t]

include hf in
theorem centralizes_map (x : Pair → L → G) (b : G) :
    Centralizes (fun r => f ∘ x r) (f b) ↔ Centralizes x b := by
  simp only [Centralizes, MulAut.conj_apply, Function.comp_apply]
  conv_rhs => simp only [← hf.eq_iff]
  simp only [map_mul, map_inv]

include hf in
/-- Subgroups inherit the normalization implication. -/
theorem subgroup_normalization (h : Normalization H) : Normalization G := by
  intro x s b p c
  have a := h _ _ _ ((presentation_map f hf x s).mpr p) ((centralizes_map f hf x b).mpr c)
  apply hf
  simpa only [Function.comp_apply, cm, MulAut.conj_apply, map_mul, map_one, map_inv] using a

#print axioms presentation_map
#print axioms subgroup_normalization

end MIPStar.ConnesRel

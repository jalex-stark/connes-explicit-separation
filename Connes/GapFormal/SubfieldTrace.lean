import Connes.GapFormal.PrismKey
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Subfield.Basic

/-! Dinur/paper/costweighted.tex, costreuse.tex. Work inside the large
field with the fixed field of the ninth Frobenius. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [CharP F 2]

/-- Ninth iterate of the characteristic-two Frobenius (sec:weighted). -/
def bar (F : Type) [Field F] [CharP F 2] := iterateFrobenius F 2 9
/-- Subfield fixed by the ninth Frobenius (sec:weighted). -/
def fixed (F : Type) [Field F] [CharP F 2] := (bar F).eqLocusField (RingHom.id F)
/-- Carrier of the fixed subfield (sec:weighted). -/
abbrev K (F : Type) [Field F] [CharP F 2] := ↥(fixed F)

/-- Conjugation fixes every element of the subfield (sec:weighted). -/
lemma fixed_bar (a : K F) : bar F a = (a:F) := a.property

variable [Fintype F] (q : Fintype.card F = 2^18)
include q in
/-- Applying the ninth Frobenius twice gives the identity in the large field (sec:weighted). -/
theorem involution (x : F) : bar F (bar F x) = x := by
  change (x^(2^9:ℕ))^(2^9:ℕ) = x
  rw [← pow_mul,show (2^9:ℕ)*2^9 = Fintype.card F from q.symm]
  exact FiniteField.pow_card x

/-- Trace from the quadratic extension to the fixed subfield (sec:weighted). -/
def tr (x : F) : K F := ⟨x+bar F x,by
  change bar F _ = x+bar F x
  rw [map_add,involution q,add_comm]⟩

/-- Norm from the quadratic extension to the fixed subfield (sec:weighted). -/
def norm (x : F) : K F := ⟨x*bar F x,by
  change bar F _ = x*bar F x
  rw [map_mul,involution q,mul_comm]⟩

/-- Trace is additive (sec:weighted). -/
lemma add (x y : F) : tr q (x+y) = tr q x+tr q y := by
  apply Subtype.ext
  change x+y+bar F (x+y) = x+bar F x+(y+bar F y)
  rw [map_add,add_add_add_comm x y]

/-- Trace preserves differences (sec:weighted). -/
lemma sub (x y : F) : tr q (x-y) = tr q x-tr q y := by
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add]

/-- Trace is linear over the fixed subfield (sec:weighted). -/
lemma linear (a : K F) (x : F) : tr q (a*x) = a*tr q x := by
  apply Subtype.ext
  change (a:F)*x+bar F (a*x) = (a:F)*(x+bar F x)
  rw [map_mul,fixed_bar,mul_add]

/-- Scaling by a subfield element multiplies the norm by its square (sec:weighted). -/
lemma scale (a : K F) (x : F) : norm q (a*x) = a^2*norm q x := by
  apply Subtype.ext
  change (a:F)*x*bar F (a*x) = (a:F)^2*(x*bar F x)
  rw [map_mul,fixed_bar]
  ring

/-- The trace vanishes exactly on the fixed elements (sec:weighted). -/
lemma kernel (x : F) : tr q x = 0 ↔ bar F x = x := by
  rw [Subtype.ext_iff]
  change x+bar F x = 0 ↔ _
  rw [add_eq_zero_iff_neg_eq,CharTwo.neg_eq,eq_comm]

/-- Every subfield element has zero trace in characteristic two (sec:weighted). -/
lemma vanishes (a : K F) : tr q a = 0 := (kernel q _).mpr (fixed_bar a)

/-- A nonzero element has nonzero relative norm (sec:weighted). -/
lemma norm_ne {x : F} (h : x ≠ 0) : norm q x ≠ 0 := fun e =>
  mul_ne_zero h ((map_ne_zero_iff _ (bar F).injective).mpr h) (Subtype.ext_iff.mp e)

#print axioms involution
#print axioms linear
#print axioms scale
#print axioms kernel
#print axioms norm_ne
end MIPStar.GapFormal.ScalePrice.Hash

import Connes.GapFormal.CircuitMul

/-! costpacked.tex. Cubic interpolation of the product of two bits. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}
variable [CharP F 2] (r : First.Root F)
open First (Root cancel)

/-- The quadratic extractor returns the second bit of a packed pair (sec:packed). -/
lemma second_bit (x y : F) (a : x^2=x) (b : y^2=y) :
    Root.low (x+r.val*y) = y := by
  rw [Root.low,add_sq,mul_pow,a,b]
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  linear_combination y * r.relation + x*r.val*y*h + cancel x

/-- Two extractor equations characterize the required packed value (sec:packed). -/
lemma two_bits (x y z : F) (a : x^2=x) (b : y^2=y) :
    r.high z = x ∧ Root.low z = y ↔ z = x+r.val*y := by
  constructor
  · rintro ⟨h,k⟩
    rw [← h,← k,Root.high,add_assoc,cancel,add_zero]
  · rintro rfl
    exact ⟨by rw [Root.high,second_bit r x y a b,add_assoc,cancel,add_zero],
      second_bit r x y a b⟩

/-- Express the product of the bits using the packed value and its powers (sec:packed). -/
lemma output (x y : F) (a : x^2=x) (b : y^2=y) :
    (x+r.val*y)^3 + (x+r.val*y)^2 - r.val*y = x*y := by
  have h := second_bit r x y a b
  unfold Root.low at h
  linear_combination (x+r.val*y)*h + r.val*b

#print axioms two_bits
#print axioms output
end MIPStar.GapFormal.ScalePrice.Circuit

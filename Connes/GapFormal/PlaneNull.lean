import Connes.GapFormal.PlaneCut

/-! costprofile.tex. Why retaining the second input only on killed slices suffices. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

variable {P J G : F[X][Y]}

/-- Specializing a row preserves multiplication (prop:collision). -/
lemma row_mul (p q : F[X][Y]) (y : F) : row (p*q) y = row p y * row q y :=
  eval_mul

/-- Specializing a row preserves addition (prop:collision). -/
lemma row_add (p q : F[X][Y]) (y : F) : row (p+q) y = row p y + row q y :=
  eval_add

/-- Specializing a row preserves subtraction (prop:collision). -/
lemma row_sub (p q : F[X][Y]) (y : F) : row (p-q) y = row p y - row q y :=
  eval_sub p q (C y)

variable {r : F → F[X]}

/-- Cancel the common factor on an unexceptional row (prop:collision). -/
lemma reduce_row (k : Agrees (G*P) (G*J) r) {y : F} (h : row G y ≠ 0) :
    row J y = row P y * r y := by
  have e := k y
  rw [row_mul,row_mul,mul_assoc] at e
  exact mul_left_cancel₀ h e

/-- The projected combination forces a zero row including on the exceptional set
(prop:collision). -/
lemma project_null (k : Agrees (G*P) (G*J) r) {U V : F[X][Y]} {y : F}
    (h : project r U V y = 0) (e : row G y = 0 → row V y = 0) :
    row (U*P + V*J) y = 0 := by
  rw [row_add,row_mul,row_mul]
  by_cases z : row G y = 0
  · rw [project,e z,zero_mul,add_zero] at h
    rw [h,e z,zero_mul,zero_mul,add_zero]
  rw [reduce_row k z]
  unfold project at h
  linear_combination row P y * h

#print axioms project_null
end MIPStar.GapFormal.ScalePrice.Plane

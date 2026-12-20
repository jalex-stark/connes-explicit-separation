import Connes.GapFormal.CircuitGate

/-! costcircuit.tex. Recover the bilinear product from four unary cubics. -/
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

omit [CharP F 2] in
/-- Isolate the mixed cubic monomial by subtracting two scaled cubic differences (sec:packing). -/
private lemma identity (z x y : F) :
    z^2*((x+y)^3 - x^3 - y^3) - ((x+z*y)^3 - x^3 - z^3*y^3) =
      (z^2-z)*3*(x^2*y) := by ring

/-- Recover a square times a linear factor using unary cubes (sec:packing). -/
lemma product (x y : F) :
    r.val^2*((x+y)^3 - x^3 - y^3) - ((x+r.val*y)^3 - x^3 - r.val^3*y^3) = x^2*y := by
  have h : r.val^2-r.val = 1 := by
    rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right (First.cancel r.val),r.relation]
  have k : (3:F) = 1 := by
    linear_combination First.cancel (1:F)
  rw [identity,h,k,one_mul,one_mul]

variable [Fintype F]

/-- Choose the square root from the inverse of Frobenius (sec:packing). -/
def half (x : F) : F :=
  (Finite.injective_iff_surjective.mp (frobenius F 2).injective x).choose

/-- The chosen value squares to its input (sec:packing). -/
lemma half_sq (x : F) : half x ^ 2 = x :=
  (Finite.injective_iff_surjective.mp (frobenius F 2).injective x).choose_spec

/-- Force the square root of an available field expression in a single cell (sec:packing). -/
lemma Seen.root (h : Seen a f) : Can a 1 (fun b => Stored b (fun x => half (f x))) := by
  refine gate h h (p:=fun y => y^2) (q:=fun y => y^2) (fun i => Formula.power i 2)
    (fun i => Formula.power i 2) _ ?_
  intro x z
  rw [and_self]
  exact ⟨fun he => (frobenius F 2).injective (he.trans (half_sq _).symm),
    fun he => he.symm ▸ half_sq _⟩

#print axioms product
#print axioms Seen.root
end MIPStar.GapFormal.ScalePrice.Circuit

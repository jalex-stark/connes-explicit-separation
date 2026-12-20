import Connes.GapFormal.SumGrid
import Mathlib.LinearAlgebra.Lagrange

/-! Dinur/paper/costdirections.tex and costpacked.tex. Interpolate
arbitrary weights on the full grid, keeping each degree at most 14. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

variable (E : Fin 15 ↪ F)

/-- Product of univariate Lagrange basis polynomials for one grid node (sec:directions). -/
def cardinal (a : Grid) (z : Point F) :=
  ∏ i, (Lagrange.basis univ E (a i)).eval (z i)

/-- The product basis is a Kronecker delta on the grid (sec:directions). -/
lemma at_node (a b : Grid) :
    cardinal E a (grid E b) = if a = b then 1 else 0 := by
  unfold cardinal grid
  split
  next h =>
    subst b
    exact prod_eq_one fun i _ => Lagrange.eval_basis_self E.injective.injOn (mem_univ _)
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne hi (mem_univ _))

/-- Every cardinal function has individual degree at most fourteen (sec:directions). -/
lemma cardinal_degree (a : Grid) : Individual 14 (cardinal E a) := by
  intro j z
  let k := ∏ i ∈ univ.erase j, (Lagrange.basis univ E (a i)).eval (z i)
  refine ⟨Lagrange.basis univ E (a j)*C k,?_,?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C,Lagrange.natDegree_basis E.injective.injOn (mem_univ _),
      card_univ,Fintype.card_fin]
  · intro t
    dsimp only
    rw [eval_mul,eval_C,cardinal,← mul_prod_erase _ _ (mem_univ j),Function.update_self]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1])

/-- Extend arbitrary grid values by multivariate product interpolation (sec:directions). -/
def extend (f : Grid → F) (z : Point F) := ∑ a, cardinal E a z*f a

/-- The interpolated function has individual degree at most fourteen (sec:directions). -/
lemma degree (f : Grid → F) : Individual 14 (extend E f) := by
  intro j z
  exact Degree.sum (v:=fun a t => cardinal E a (Function.update z j t)*f a)
    (fun a => (cardinal_degree E a j z).mul (Degree.const 0 (f a)))

/-- Interpolation returns the given values at every grid point (sec:directions). -/
lemma agrees (f : Grid → F) (b : Grid) : extend E f (grid E b) = f b := by
  simp [extend,at_node]

#print axioms cardinal_degree
#print axioms degree
#print axioms agrees
end MIPStar.GapFormal.ScalePrice.SumTest

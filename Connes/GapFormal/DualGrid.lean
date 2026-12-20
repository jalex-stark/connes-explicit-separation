import Connes.GapFormal.HankelLabel

/-! Dinur/paper/costdirections.tex. Tensor products of univariate
coefficient functionals separate the monomials in the highest parts.
This auxiliary grid is in the original coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Polynomial
open scoped Polynomial

open Adjacent
variable (E : Fin 15 ↪ F)

/-- Coefficient functional on one univariate Lagrange basis polynomial (sec:directions). -/
def dual (a b : Fin 15) := (Lagrange.basis univ E b).coeff a.val

/-- The univariate functional selects only the matching power (sec:directions). -/
lemma extract (a c : Fin 15) :
    (∑ b : Fin 15, E b^c.val*dual E a b) = if a = c then 1 else 0 := by
  have h : (X^c.val : F[X]).degree < ↑(#(univ : Finset (Fin 15))) := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast c.isLt
  have e := congrArg (fun p : F[X] => p.coeff a.val)
    (Lagrange.eq_interpolate E.injective.injOn h)
  simpa only [Lagrange.interpolate_apply,eval_pow,eval_X,finset_sum_coeff,coeff_C_mul,
    coeff_X_pow,dual,Fin.val_inj,eq_comm] using e.symm

/-- Product of coefficient functionals on the interpolation grid (sec:directions). -/
def kernel (a : Exponent) (v : Grid) := ∏ i, dual E (a.val i) (v i)

/-- The product functional separates any two admissible monomials (sec:directions). -/
theorem extract_mono (a b : Exponent) :
    (∑ v, mono b (grid E v)*kernel E a v) = if a = b then 1 else 0 := by
  unfold mono grid kernel
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin 18) t => E t^(b.val i).val * dual E (a.val i) t)]
  simp_rw [extract]
  split
  next e => subst b; simp
  next e =>
    obtain ⟨i,h⟩ := Function.ne_iff.mp (Subtype.val_injective.ne e)
    exact prod_eq_zero (mem_univ i) (if_neg h)

include E in
/-- A vanishing linear combination of grid monomials has zero coefficients (sec:directions). -/
theorem unique_mono {c : Exponent → F} (h : ∀ x, ∑ a, c a*mono a x = 0) (b) :
    c b = 0 := by
  have m : (∑ v, (∑ a, c a*mono a (grid E v))*kernel E b v) = 0 := by
    simp only [h,zero_mul,sum_const_zero]
  simp only [Finset.sum_mul,mul_assoc] at m
  rw [sum_comm] at m
  simp only [← Finset.mul_sum,extract_mono] at m
  simpa using m

#print axioms extract
#print axioms extract_mono
#print axioms unique_mono
end MIPStar.GapFormal.ScalePrice.Codes

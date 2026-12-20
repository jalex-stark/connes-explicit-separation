import Connes.GapFormal.DecodeTau
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! costlines.tex, lem:planes. Bivariate polynomials and the two orientations. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


/-- Degree in the first variable computed by exchanging variables (lem:planes). -/
def dx (p : F[X][Y]) := (swap p).natDegree
/-- Degree in the second variable (lem:planes). -/
def dy (p : F[X][Y]) := p.natDegree
/-- Specialize the second variable to obtain a row polynomial (lem:planes). -/
def row (p : F[X][Y]) (y : F) := p.eval (C y)

/-- Exchanging the two variables twice fixes the polynomial (lem:planes). -/
lemma swap_twice (p : F[X][Y]) : swap (swap p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      swap_C,swap_map_C,swap_Y,swap_X]

/-- Variable exchange interchanges the two degree bounds (lem:planes). -/
lemma dx_swap (p : F[X][Y]) : dx (swap p) = dy p := by rw [dx,swap_twice,dy]

/-- Evaluate a row after swapping the two coordinates (lem:planes). -/
lemma swap_eval (p : F[X][Y]) (x y : F) : (row (swap p) x).eval y = (row p y).eval x := by
  have i := aevalAeval_swap y x p
  rw [coe_aevalAeval_eq_evalEval,coe_aevalAeval_eq_evalEval] at i
  exact i

/-- Express row specialization by mapping the coefficients of the swapped polynomial
(lem:planes). -/
lemma row_eq (p : F[X][Y]) (y : F) : row p y = (swap p).map (evalRingHom y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [row,eval_add,map_add,Polynomial.map_add,← hp,← hq]; rfl
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,row,eval_mul,eval_C,eval_pow,eval_X,
      map_mul,map_pow,swap_C,swap_Y,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,coe_evalRingHom,eval_X]
    congr 1
    ext i
    rw [coeff_map,coeff_map,coe_evalRingHom,eval_C]

/-- Each row has degree bounded by the first degree (lem:planes). -/
lemma row_degree (p : F[X][Y]) (y : F) : (row p y).natDegree ≤ dx p := by
  rw [row_eq]
  exact natDegree_map_le

#print axioms swap_twice
#print axioms swap_eval
#print axioms row_degree
end MIPStar.GapFormal.ScalePrice.Plane

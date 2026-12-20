import Connes.GapFormal.PromptSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! Dinur/paper/costdirections.tex and costpacked.tex. Coefficient
vectors give degree bounds and distinct reports rarely agree. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Polynomial Finset
open scoped Polynomial
set_option maxHeartbeats 600000
variable {F : Type} [Field F] {n : ℕ}

/-- Polynomial with the prescribed finite list of coefficients (sec:directions). -/
def poly (v : Fin (n+1) → F) := ∑ i, C (v i)*X^i.val
/-- Evaluate a coefficient vector at a field element (sec:directions). -/
def evalAt (t : F) (v : Fin (n+1) → F) := (poly v).eval t

/-- Read back a listed coefficient from its polynomial (sec:directions). -/
lemma coeff_at (v : Fin (n+1) → F) (i : Fin (n+1)) :
    (poly v).coeff i.val = v i := by
  simp only [poly,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
  simp

/-- Expand report evaluation as a finite power sum (sec:directions). -/
lemma evaluate (t : F) (v : Fin (n+1) → F) :
    evalAt t v = ∑ i, v i*t^i.val := by
  simp only [evalAt,poly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]

/-- A list of length n plus one has degree at most n (sec:directions). -/
theorem poly_degree (v : Fin (n+1) → F) :
    (poly v).natDegree ≤ n := by
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

/-- Different coefficient vectors define different polynomials (sec:directions). -/
theorem poly_injective : Function.Injective (poly (n:=n) (F:=F)) := by
  intro u v h
  funext i
  rw [← coeff_at u i,h,coeff_at]

/-- List the coefficients through degree n (sec:directions). -/
def array (p : F[X]) (i : Fin (n+1)) := p.coeff i.val

/-- Rebuild a bounded-degree polynomial from its listed coefficients (sec:directions). -/
theorem rebuild (p : F[X]) (h : p.natDegree ≤ n) :
    poly (array (n:=n) p) = p := by
  ext k
  by_cases e : k < n+1
  · exact coeff_at (array p) ⟨k,e⟩
  · have hk : n < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((poly_degree _).trans_lt hk),
      coeff_eq_zero_of_natDegree_lt (h.trans_lt hk)]

variable [Fintype F] [DecidableEq F]

/-- A nonzero polynomial of degree at most n has at most n roots (sec:directions). -/
lemma root_set {p : F[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ n) :
    #{x : F | p.eval x = 0} ≤ n := by
  have e : univ.filter (fun x => p.eval x = 0) ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (mem_filter.mp hx).2)
  exact (card_le_card e).trans ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd))

/-- Distinct reports agree on at most n field elements (sec:directions). -/
lemma roots_diff {u v : Fin (n+1) → F} (h : u ≠ v) :
    #{x : F | evalAt x u = evalAt x v} ≤ n := by
  have e := root_set (p:=poly u-poly v) (sub_ne_zero.mpr (poly_injective.ne h))
    (natDegree_sub_le _ _ |>.trans (max_le (poly_degree _) (poly_degree _)))
  simpa only [eval_sub,sub_eq_zero,evalAt] using e

/-- Divide the root count by the field size to price uniform evaluation collisions
(sec:directions). -/
lemma collision (k : ℕ) :
    HS.Collision (Draw.uniform F) (evalAt (n:=k)) (k/(Fintype.card F:ℝ)) := by
  intro u v h
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast roots_diff h) (by positivity)

/-- Apply the degree-56 collision estimate to the actual full reports (sec:directions). -/
theorem report_collision (q : Fintype.card F = 2^18) :
    HS.Collision (Draw.uniform F) (evalAt (n:=56)) W.rootError := by
  simpa only [q,Nat.cast_pow,Nat.cast_ofNat,W.rootError,show (2:ℝ)^18 = 262144 by norm_num]
    using (collision (F:=F) 56)

#print axioms rebuild
#print axioms root_set
#print axioms collision
#print axioms report_collision
end MIPStar.GapFormal.ScalePrice.Wire

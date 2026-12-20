import Connes.GapFormal.PlaneKernel

/-! costprofile.tex, eq:asym. Encode short univariate polynomials by their coefficients. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


/-- Record the first coefficients of a univariate polynomial (eq:asym). -/
def cut (n : ℕ) (p : F[X]) (i : Fin n) := p.coeff i.val

/-- Short coefficient records identify polynomials below the cutoff degree (eq:asym). -/
lemma cut_inj {p q : F[X]} (hp : p.natDegree < n) (hq : q.natDegree < n)
    (h : cut n p = cut n q) : p = q := by
  ext i
  by_cases k : i < n
  · exact congrFun h ⟨i,k⟩
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (le_of_not_gt k)),
    coeff_eq_zero_of_natDegree_lt (hq.trans_le (le_of_not_gt k))]

/-- Specialize the two test polynomials and combine using the row answer (eq:asym). -/
def project (r : F → F[X]) (U V : F[X][Y]) (y : F) := row U y + row V y * r y

/-- Bound the degree of the specialized combination (eq:asym). -/
lemma project_deg {r : F → F[X]} (hr : Bounds d r) {U V : F[X][Y]}
    (u : dx U < n+d) (v : dx V < n) (y : F) :
    (project r U V y).natDegree < n+d := by
  exact (natDegree_add_le _ _).trans_lt (max_lt ((row_degree _ _).trans_lt u)
    (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le
      ((row_degree _ _).trans_lt v) (hr y))))

/-- Equal projected answers give a vanishing combination for the differences (eq:asym). -/
lemma project_diff {r : F → F[X]} {U V A B : F[X][Y]} {y : F}
    (h : project r U V y = project r A B y) :
    project r (U-A) (V-B) y = 0 := by
  simp only [project,row,eval_sub,sub_mul] at h ⊢
  linear_combination h

#print axioms cut_inj
#print axioms project_deg
end MIPStar.GapFormal.ScalePrice.Plane

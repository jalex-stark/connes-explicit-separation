import Connes.GapFormal.ImageRule
import Connes.GapFormal.SquareCost
import Connes.GapFormal.Entropy

/-! Dinur/paper/costexpose.tex, eq:expbudget. Average the dual inequality
in the exact finite factor, keeping an operator-valued cost per branch. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
/-- The product of two weighted stacks is the weighted sum of block products (eq:expbudget). -/
lemma stack_cross (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (B C : Fin n → Op ι) :
    (stack w B)ᴴ * stack w C = ∑ j, w j • ((B j)ᴴ * C j) := by
  calc
    _ = ∑ j, (Real.sqrt (w j) • B j)ᴴ * (Real.sqrt (w j) • C j) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stack, Matrix.of_apply,
        Matrix.sum_apply, Fintype.sum_prod_type]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Real.mul_self_sqrt (hw j)]

variable {K J : Type} {D : K → Op ι} {pos : ∀ t, 0 ≤ D t} {cost : J → Penalty}
  (Q : ImageRule (spectra D pos) cost) (u v : K)

/-- Branch entropy remainder before taking the conditional mean (eq:expbudget). -/
def bill := ∑ j, Q.w j • charge (pos u) (pos v) (Q.p j)

/-- Exact quadrature evaluates the sum of node prices as a scalar fee times the effect
(eq:expbudget). -/
lemma price_sum (k : J) :
    (∑ j, Q.w j • nodePrice (pos u) (cost k) (Q.p j)) = (cost k).fee • D u := by
  simp_rw [nodePrice,← map_smul]
  rw [← map_sum]
  conv_rhs => rw [← act_eig (pos u), ← map_smul]
  apply congrArg (act (pos u))
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact (Q.image k (u,i) (eig_nonneg (pos u) i)).trans (mul_comm ..)

/-- Sum the unprojected Gram estimate over the common quadrature (eq:expbudget). -/
lemma full_cost :
    gram (matrixAt Q.toRule u - matrixAt Q.toRule v) ≤ bill Q u v := by
  rw [matrixAt,matrixAt,stack_sub,gram_stack _ Q.weight]
  exact sum_le_sum fun j _ => smul_le_smul_of_nonneg_left
    (full_node (pos u) (pos v) (Q.node j)) (Q.weight j)

/-- The integrated charge is positive semidefinite (eq:expbudget). -/
lemma bill_nn : 0 ≤ bill Q u v :=
  (Matrix.posSemidef_conjTranspose_mul_self _).nonneg.trans (full_cost Q u v)

/-- The dual variable tests the off-diagonal Gram block of the same two factors (eq:expbudget). -/
theorem integrated_dual (k : J) (T : Op ι) :
    let F := matrixAt Q.toRule u
    let H := F - matrixAt Q.toRule v
    (cost k).b • gram H + (Tᴴ * (Fᴴ * H) + (Fᴴ * H)ᴴ * T) ≤
      (cost k).a • bill Q u v + (cost k).fee • (Tᴴ * D u * T) := by
  have h := sum_le_sum (s := univ) fun j _ => smul_le_smul_of_nonneg_left
    (dual_node (pos u) (pos v) (cost k) (Q.node j) T) (Q.weight j)
  simp only [smul_add, sum_add_distrib, smul_comm (Q.w _) (cost k).b,
    smul_comm (Q.w _) (cost k).a, ← Finset.smul_sum] at h
  have hp : (∑ j, Q.w j • (Tᴴ * nodePrice (pos u) (cost k) (Q.p j) * T)) =
      (cost k).fee • (Tᴴ * D u * T) := by
    calc
      _ = Tᴴ * (∑ j, Q.w j • nodePrice (pos u) (cost k) (Q.p j)) * T := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by rw [price_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [hp] at h
  dsimp only
  rw [matrixAt,matrixAt,stack_sub,gram_stack _ Q.weight,stack_cross _ Q.weight]
  simp only [bill,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,star_trivial,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  exact h

#print axioms full_cost
#print axioms bill_nn
#print axioms integrated_dual
end MIPStar.GapFormal.Image

module

public import Connes.Block.Twirl

@[expose] public section
/-!
# A finite-dimensional bicommutant proof

Each map from one input column to one output column of the trace
expectation onto A is a d by d matrix. Left A-linearity puts that
matrix in the commutant. Every element of the double commutant
therefore commutes with these column maps, and hence is fixed by
the expectation.
-/
namespace MIPStar.Connes.ATCutTwirl
open Matrix Microstate ConnesALT ConnesRound Block
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} (A : Alg d)

def complement (A : Alg d) : Alg d := StarSubalgebra.centralizer ℂ (A : Set (M d))

theorem comm {x b : M d} (hx : x ∈ A) (hb : b ∈ complement A) : x*b = b*x :=
  ((StarSubalgebra.mem_centralizer_iff ℂ).mp hb x hx).1

theorem commute_mem {b : M d} (h : ∀ x ∈ A, x*b = b*x) : b ∈ complement A :=
  (StarSubalgebra.mem_centralizer_iff ℂ).mpr fun x hx => ⟨h x hx,h _ (A.star_mem' hx)⟩

variable [NeZero d]

theorem hom (c : ℂ) (x : M d) : E A (c • x) = c • E A x := by
  simpa only [Matrix.smul_mul,one_mul] using E_left A (A.smul_mem A.one_mem c) x

omit [NeZero d] in
theorem expand (x : M d) (i k : Fin d) :
    x * Matrix.single k i 1 = ∑ j, (x j k) • Matrix.single j i (1:ℂ) := by
  ext r s
  rw [Matrix.sum_apply]
  by_cases e : s = i
  · subst s
    rw [Matrix.mul_single_apply_same]; simp [Matrix.single]
  simp [Matrix.single,Ne.symm e,Matrix.mul_apply]

def column (i j : Fin d) : M d := Matrix.of fun r k => E A (Matrix.single k i 1) r j

theorem left (i j r k : Fin d) (x : M d) :
    (column A i j * x) r k = E A (x * Matrix.single k i 1) r j := by
  rw [expand,map_sum,Matrix.sum_apply,Matrix.mul_apply]
  simp only [hom,Matrix.smul_apply,smul_eq_mul,column,Matrix.of_apply,mul_comm]

theorem right (i j r k : Fin d) (x : M d) :
    (x * column A i j) r k = (x * E A (Matrix.single k i 1)) r j := by
  simp only [Matrix.mul_apply,column,Matrix.of_apply]

theorem column_mem (i j : Fin d) : column A i j ∈ complement A := by
  apply commute_mem
  intro x hx
  ext r k
  rw [left,right,E_left A hx]

theorem bicommutant : complement (complement A) = A := by
  apply le_antisymm
  · intro x hx
    have he (k : Fin d) : E A (x * Matrix.single k k 1) = x * E A (Matrix.single k k 1) := by
      ext r j
      rw [←left,←right,comm (complement A) (column_mem A k j) hx]
    have h := congrArg (fun f : Fin d → M d => ∑ k, f k) (funext he)
    simp only [←map_sum,←Finset.mul_sum,Matrix.sum_single_one,E_one,Matrix.mul_one] at h
    exact h ▸ E_mem A x
  intro x hx
  exact commute_mem _ (fun _ hb => (comm A hx hb).symm)

end
end MIPStar.Connes.ATCutTwirl

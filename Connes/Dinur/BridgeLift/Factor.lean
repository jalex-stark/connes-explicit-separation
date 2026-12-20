import Connes.Dinur.Bridge
import Connes.Dinur.BridgeLift.Resolvent

/-!
# A simultaneous finite lift for comparison-game extraction

The scalar quadrature uses all eigenvalues of the finite family. Each node gives
one common block of the output. No invertibility assumption is made on an effect
and no relation between different eigenbases is needed.
-/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeLift
open MIPStar.Connes.Dinur.Bridge
open Matrix
open scoped MatrixOrder

variable {ι : Type} {n : ℕ}

/-- Stack square-root weighted matrices vertically. -/
def stack (w : Fin n → ℝ) (B : Fin n → Op ι) : Matrix (Fin n × ι) ι ℂ :=
  Matrix.of fun k i => (Real.sqrt (w k.1) • B k.1) k.2 i

lemma stack_sub (w : Fin n → ℝ) (B C : Fin n → Op ι) :
    stack w B - stack w C = stack w (fun j => B j - C j) := by
  ext k i
  simp only [stack, Matrix.sub_apply, Matrix.of_apply, smul_sub]

lemma gram_stack [Fintype ι] (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (B : Fin n → Op ι) :
    gram (stack w B) = ∑ j, w j • gram (B j) := by
  calc
    _ = ∑ j, gram (Real.sqrt (w j) • B j) := by
      ext a b
      simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, stack, Matrix.of_apply,
        Matrix.sum_apply, Fintype.sum_prod_type]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [gram, gram, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (hw j)]

section family

variable [Fintype ι] [DecidableEq ι] {T : Type} {D : T → Op ι} {pos : ∀ t, 0 ≤ D t} (Q : Rule (spectra D pos))

def matrixAt (t : T) : Matrix (Fin Q.n × ι) ι ℂ :=
  stack Q.w (fun j => block (pos t) (Q.p j))

theorem matrixAt_gram (t : T) : gram (matrixAt Q t) = D t := by
  rw [matrixAt, gram_stack _ Q.weight]
  simp_rw [gram, block_star]
  exact block_square Q t

theorem matrixAt_shift {Ω : Type} [Fintype Ω] (t : T) (u : Ω → T) (p : Ω → ℝ) (a : ℝ)
    (hp : ∀ o, 0 ≤ p o) (ha : 0 ≤ a)
    (hv : (∑ o, p o • ((D (u o) - D t) * (D (u o) - D t))) ≤ a • (D t - D t * D t)) :
    (∑ o, p o • gram (matrixAt Q (u o) - matrixAt Q t)) ≤ a • (1 - D t) := by
  simp_rw [matrixAt, stack_sub, gram_stack _ Q.weight, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine le_trans ?_ (smul_le_smul_of_nonneg_left (block_price Q t) ha)
  rw [Finset.smul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hb := smul_le_smul_of_nonneg_left (block_average pos t u p a hp hv (Q.node j)) (Q.weight j)
  rw [Finset.smul_sum, smul_comm (Q.w j) a] at hb
  simpa only [smul_comm (Q.w j)] using hb

end family

/-- The bound is conditional on the variance inequality. In this form the
factorization works for any positive family, without an upper spectral cutoff. -/
theorem factor_nonneg {T ι : Type} [Fintype T] [Fintype ι] [DecidableEq ι]
    (D : T → Op ι) (pos : ∀ t, 0 ≤ D t) : Nonempty (Lift D) := by
  obtain ⟨Q⟩ := quadrature (spectra D pos)
  exact ⟨⟨Q.n, matrixAt Q, matrixAt_gram Q, matrixAt_shift Q⟩⟩

/-- A simultaneous finite lift with the same operator bound as the integral lift. -/
theorem factor {T ι : Type} [Fintype T] [Fintype ι] [DecidableEq ι]
    (D : T → Op ι) (pos : ∀ t, 0 ≤ D t) (le : ∀ t, D t ≤ 1) : Nonempty (Lift D) := by
  have effects : ∀ t, D t ∈ Set.Icc 0 1 := fun t => ⟨pos t, le t⟩
  exact factor_nonneg D (fun t => (effects t).1)

#print axioms matrixAt_gram
#print axioms matrixAt_shift
#print axioms factor_nonneg
#print axioms factor
end MIPStar.Connes.Dinur.BridgeLift

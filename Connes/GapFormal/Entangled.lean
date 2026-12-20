import Connes.GapFormal.Mirrors
import Connes.Dinur.BridgePath.Signs

/-! Dinur/paper/squaremeasure.tex. Perfect mirrors for an arbitrary list of
finite projective measurements from the maximally entangled state. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {ι A Z : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]

/-- The normalized vectorization of the identity (sec:square). -/
def bell (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι × ι) : ℂ :=
  if i.1 = i.2 then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0

/-- The vector shared by the mirrored projective measurements has unit norm (sec:square). -/
lemma bell_norm : star (bell ι) ⬝ᵥ bell ι = 1 := by
  have h : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : ∀ i : ι × ι, star (bell ι i) * bell ι i =
      if i.1 = i.2 then (Fintype.card ι : ℂ)⁻¹ else 0 := by
    intro i
    by_cases e : i.1 = i.2
    · simp only [bell,e,if_true]
      rw [Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp [bell,e]
  simp only [dotProduct,Pi.star_apply,hs,Fintype.sum_prod_type]
  simp [h]

omit [Nonempty ι] in
/-- Bob's transpose can be moved to the right of Alice's matrix (sec:square). -/
lemma bell_apply (M N : Op ι) (i : ι × ι) :
    ((M ⊗ₖ Nᵀ) *ᵥ bell ι) i =
      (M*N) i.1 i.2 * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, bell, mul_ite, mul_apply, sum_mul]

/-- Both players measure the same list, in transposed bases (sec:square). -/
def bellStrategy (P : Z → Projectors A ι) : QStrategy Z Z A A ι ι where
  ψ := bell ι
  norm_ψ := bell_norm
  alice z := ⟨(P z).E,fun a => ((P z).pos a).posSemidef,(P z).sum⟩
  bob z := ⟨fun a => ((P z).E a)ᵀ,fun a => ((P z).pos a).posSemidef.transpose,by
    rw [← transpose_sum,(P z).sum,transpose_one]⟩

/-- Support criterion used for perfect consistency across different prompts (sec:square). -/
theorem bell_support (P : Z → Projectors A ι) {x y : Z} {a b : A}
    (h : (bellStrategy P).corr x y a b ≠ 0) : (P x).E a * (P y).E b ≠ 0 := by
  intro hz
  have hv : ((P x).E a ⊗ₖ ((P y).E b)ᵀ) *ᵥ bell ι = 0 := by
    funext i
    rw [bell_apply,hz]
    simp
  apply h
  simp only [QStrategy.corr,bellStrategy,hv,dotProduct_zero,Complex.zero_re]

/-- The opposite lists define a genuine synchronous commuting resource (sec:square). -/
def entangled [Fintype Z] (P : Z → Projectors A ι) : Synchronous Z A where
  corr := (bellStrategy P).corr
  qc_mem := ⟨_,_,_,_,(bellStrategy P).toCo,(bellStrategy P).corr_toCo⟩
  agree z a b h := by
    by_contra hn
    exact bell_support P h (proj_orthogonal (P z) a b hn)

#print axioms bell_norm
#print axioms bell_apply
#print axioms bell_support
#print axioms entangled
end MIPStar.GapFormal.Square
